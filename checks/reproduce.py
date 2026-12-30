"""Rebuild the generated Lean files in a disposable directory.

No Lean files in the project are modified. Requires Python >= 3.10.
"""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run this test with assertions enabled.")

base = Path(__file__).resolve().parent.parent
scripts = base / "scripts"
jobs = [
    ("Impact/Witness.lean", "chunk.py",
     [scripts / "ref256", "Impact/Witness.lean", "24594412/1000000000"]),
    ("Impact/Gap/Weight.lean","ampgen.py",[]),
    ("Impact/Rank/Forms.lean","timegen.py",[]),
    ("Impact/Gap/Trial.lean", "profilegen.py", []),
    ("Impact/Gap/Totals.lean", "totals.py", []),
    ("Impact/Gap/Witness.lean", "buildgap.py",
     [scripts / "mesh560", "Impact/Gap/Witness.lean"]),
]
with tempfile.TemporaryDirectory() as tmp:
    target = Path(tmp)
    (target / "Impact/Gap").mkdir(parents=True)
    (target / "Impact/Rank").mkdir()
    for output, program, args in jobs:
        subprocess.run([sys.executable, "-B", scripts / program, *args],
                       cwd=target, check=True)
    (target / "Impact/Fine").mkdir()
    (target / "scripts").mkdir()
    for name in ("fine.py","witness.py","ref1024"):
        (target / "scripts" / name).write_bytes((scripts / name).read_bytes())
    subprocess.run([sys.executable, "-B", target/"scripts"/"fine.py"], cwd=target, check=True)
    products = sorted(target.glob("Impact/**/*.lean"))
    assert len(products) == 44, len(products)
    for file in products:
        relative = file.relative_to(target)
        generated = file.read_bytes()
        if generated != (base / relative).read_bytes():
            raise SystemExit("Regeneration mismatch for " + str(relative))
        print(hashlib.sha256(generated).hexdigest(), relative, flush=True)
print("All 44 generated Lean sources are identical byte for byte.")
