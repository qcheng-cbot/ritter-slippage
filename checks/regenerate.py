"""Compare 616 generated files byte for byte in a fresh directory."""
import hashlib
from pathlib import Path
from shutil import copyfile
from subprocess import run
import sys,tempfile

if not __debug__:
    raise RuntimeError("Use Python without -O.")

base=Path(__file__).resolve().parent.parent
target=Path("Impact/Sheets")
expected={p.relative_to(base) for p in (base/target).rglob("*.lean") if p.name!="Result.lean"}
assert len(expected)==616
with tempfile.TemporaryDirectory()as tmp:
    folder=Path(tmp)
    (folder/"scripts").mkdir()
    for name in [*("sheet"+c for c in "0abcdefhijklmno"),"rays","mesh560","tilted.py",
                 "bands.py","gram.py","control.py","sheet.py"]:
        copyfile(base/"scripts"/name,folder/"scripts"/name)
    for program in ("tilted","sheet","control"):
        run([sys.executable,"-B",folder/"scripts"/f"{program}.py"],cwd=folder,check=True)
    seen={p.relative_to(folder) for p in (folder/target).rglob("*.lean")}
    assert seen==expected
    for path in sorted(seen):
        witness=(folder/path).read_bytes()
        assert witness==(base/path).read_bytes(),str(path)
        print(hashlib.sha256(witness).hexdigest(),path)
print("All 616 projection files are byte-identical.")
