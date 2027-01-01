"""Match the kernel dependency dump against all hand-written Lean theorem/lemma names."""
from pathlib import Path
from sys import argv
import re

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
theorems = set()
deps = set()
lines = Path(argv[1]).read_text(encoding='utf-8').splitlines()
for line in lines:
    mod, name, full, raw = line.split('|')
    if not full or not raw.startswith('[') or not raw.endswith(']'):
        raise SystemExit(f'Invalid entry {line}')
    axioms = {item.strip() for item in raw[1:-1].split(',') if item.strip()}
    if axioms - allowed:
        raise SystemExit(f'Unexpected dependencies for {name}: {axioms - allowed}')
    deps |= axioms
    theorems.add((mod, name))

mods = re.findall(r'^import (\w+)$', Path('Audit.lean').read_text(encoding='utf-8'), re.M)
sources = {p.stem for p in Path('.').glob('*.lean')} - {'Audit', 'Replay'}
if set(mods) != sources:
    raise SystemExit(f'Check imports in Audit.lean: {sources ^ set(mods)}')
replay = Path('Replay.lean').read_text(encoding='utf-8')
if re.findall(r'^import (\S+)', replay, re.M) != ['Lean.Replay'] + sorted(set(re.findall(r'^import (Mathlib\S*)', replay, re.M))):
    raise SystemExit('Replay must import dependencies only')
for file in ['Audit.lean','Replay.lean']:
    code = Path(file).read_text(encoding='utf-8')
    selected = re.search(r'let modules := \[(.*)\]', code)[1].replace('`','').split(', ')
    if selected != mods:
        raise SystemExit('Module list mismatch in ' + file)
expected = set()
private = 0
for mod in mods:
    code = Path(mod + '.lean').read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|run_cmd)\b', code):
        raise SystemExit(f'Inspect {mod}.lean')
    ns = []
    for line in code.splitlines():
        m = re.match(r'^namespace (\w+)', line)
        if m:
            ns.append(m[1])
        if ns and line.strip() == 'end ' + ns[-1]:
            ns.pop()
        m = re.match(r'^(?:@\[[^]]*\]\s+)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:]+)', line)
        if m:
            expected.add((mod, '.'.join(ns+[m[1]])))
            private += 'private ' in line
if expected - theorems:
    raise SystemExit(f'Missing declarations: {sorted(expected - theorems)}')
print(f'{len(mods)} proof modules, {len(expected)} named theorems/lemmas ({private} private).')
print(f'{len(lines)} kernel theorem entries including generated helpers. Dependencies: {sorted(deps)}')
for name in ['Decay.lower', 'Gap.c_pos', 'Gap.allBudgets','Gap.lower','Gap.bounds','Gap.beyond','Profiles.envelope','Joint.select','Plane.uniform','Critical.upper','RareCertificate.available','RareCertificate.upper','Uncovered.remove','Gap.sharpUpper','Gap.sharp','Gap.sharpPolicies','Gap.sublinear','Universal.coherentUpper','Mixture.upper','Mixture.ratios_eq','Mixture.sharp','TranscriptModel.Input.sharp','TranscriptModel.Input.sharpPolicies','TranscriptModel.Input.C_eq']:
    if name not in {nm for _, nm in theorems}:
        raise SystemExit('Missing ' + name)
    print('Verified', name)
