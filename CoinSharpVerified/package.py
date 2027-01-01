"""Create a deterministic local source bundle in an empty target location."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import re
import sys

root = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
name = 'CoinSharpVerified'
folder = out / name
zip_path = out / (name + '.zip')
checksum = out / (name + '.zip.sha256')
for path in (folder,zip_path,checksum):
    if path.exists():
        raise FileExistsError(path)
names = ['.gitignore','CITATION.cff','LICENSE','lean-toolchain','lean.sh','check.sh',
         'audit.py','package.py','Checks.txt','Axioms.txt']
names += [f.name for f in root.glob('*.lean')]
names += [f.name for f in root.glob('*.md')]
files = {key:(root/key).read_bytes() for key in sorted(names)}
for key, body in files.items():
    if key.endswith('.md'):
        for url in re.findall(r'\]\(([^)#]+)', body.decode('utf-8')):
            if '://' not in url and url not in files:
                raise ValueError('Missing file reference in '+key+' to '+url)
manifest = ''.join(f'{sha256(body).hexdigest()}  {key}\n' for key,body in files.items())
files['SHA256SUMS.txt'] = manifest.encode()
folder.mkdir()
with ZipFile(zip_path,'x') as target:
    for key, body in files.items():
        (folder/key).write_bytes(body)
        entry = ZipInfo(name+'/'+key, (2026,12,31,0,0,0))
        entry.create_system = 3
        entry.external_attr = (0o100755 if key.endswith('.sh') else 0o100644) << 16
        target.writestr(entry, body, compress_type=ZIP_DEFLATED, compresslevel=9)
with ZipFile(zip_path) as saved:
    assert saved.testzip() is None
    assert len(saved.namelist()) == len(files)
    for key, body in files.items():
        assert saved.read(name+'/'+key) == (folder/key).read_bytes() == body
digest = sha256(zip_path.read_bytes()).hexdigest()
checksum.write_bytes(f'{digest}  {zip_path.name}\n'.encode())
print(f'{len(files)} files, {zip_path.stat().st_size} bytes, SHA256 {digest}')
