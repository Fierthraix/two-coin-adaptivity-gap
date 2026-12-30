"""Enforce coverage and allowed Lean proof dependencies after kernel checks."""
from pathlib import Path
from sys import argv
import re

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
report = Path(argv[1]).read_text(encoding='utf-8')
seen = set()
deps = set()
pattern = r"'([\w.']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
for theorem, values in re.findall(pattern, report):
    axioms = {item.strip() for item in values.split(',') if item.strip()}
    if axioms - allowed:
        raise SystemExit(f'Unexpected axioms for {theorem}: {axioms - allowed}')
    deps |= axioms
    seen.add(theorem)

expected = set()
for path in Path('.').glob('*.lean'):
    if path.stem == 'Audit':
        continue
    code = path.read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b', code):
        raise SystemExit(f'Inspect {path}')
    namespace = re.search(r'^namespace (\w+)', code, re.M)[1]
    for name in re.findall(r'^(?:@\[[^]]*\]\s+)?theorem (\S+)', code, re.M):
        expected.add(namespace + '.' + name)
if seen != expected:
    raise SystemExit(f'Difference in audit coverage: {sorted(seen ^ expected)}')
print(f'{len(seen)} declarations audited. Axioms: {sorted(deps)}')
