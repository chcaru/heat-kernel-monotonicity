"""Produce paper 03 release assets from a commit, or check an unpacked archive."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
TAG = "classification-v1.0"
ZIP = TAG + "-sources.zip"
PIN = "bf5faf2205c9c0b3f59e6b1657202c01f89c7381"
COPIES = {"03-classification.pdf": "symmetric/paper/classification.pdf",
          "VERIFY.md": "symmetric/VERIFY.md"}
EXACT = ["verify/check_classification.py", "verify/audit_classification.py", "verify/check_global.py"]


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def digest(b):
    return sha256(b).hexdigest()


def sources(commit):
    tree = git("ls-tree", "-rz", commit, "--", "LICENSE", "symmetric/", *EXACT)
    bodies = {}
    for line in tree.rstrip(b"\0").split(b"\0"):
        meta, name = line.decode().split("\t", 1)
        mode, kind, oid = meta.split()
        require(kind == "blob" and mode in {"100644", "100755"}, f"Unexpected object {name}")
        require(not name.startswith("/") and "\\" not in name and
                not {".lake", ".git", "..", "__pycache__"}.intersection(name.split("/")), name)
        bodies[name] = oid
    batch = subprocess.run(["git", "cat-file", "--batch"], input=(
        "\n".join(bodies.values()) + "\n").encode(), cwd=ROOT, check=True,
        stdout=subprocess.PIPE).stdout
    files = {}
    pos = 0
    for name, oid in bodies.items():
        end = batch.index(b"\n", pos)
        key, kind, size = batch[pos:end].decode().split()
        require(key == oid and kind == "blob", f"Missing object {name}")
        pos = end + 1
        files[name] = batch[pos:pos+int(size)]
        pos += int(size)
        require(batch[pos:pos+1] == b"\n", "Invalid git batch response")
        pos += 1
    require(pos == len(batch), "Unexpected extra git data")
    require(all(p in files for p in ["LICENSE", *EXACT, *COPIES.values(),
                                      "symmetric/lean/lake-manifest.json",
                                      "symmetric/verify/requirements.txt"]), "Incomplete checkout")
    require(sum(p.startswith("symmetric/lean/PolarHeat/") and p.endswith(".lean")
                for p in files) == 590, "Module inventory changed")
    return files


def manifest(files, commit):
    return {"repository": "https://github.com/chcaru/heat-kernel-monotonicity",
            "tag": TAG, "commit": commit, "proof_revision": PIN,
            "guide": "symmetric/VERIFY.md",
            "sha256": {p: digest(files[p]) for p in sorted(files)}}


def make(dest, revision):
    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    git("merge-base", "--is-ancestor", PIN, commit)
    require(not git("diff", "--name-only", PIN, commit, "--",
                    "symmetric/lean", "symmetric/exceptional.py", *EXACT),
            "Cited proofs or tables changed")
    files = sources(commit)
    files["SOURCE.json"] = (json.dumps(manifest(files, commit), indent=2) + "\n").encode()
    dest.mkdir(parents=True, exist_ok=False)
    # Stored entries avoid dependence on the host compression library.
    with ZipFile(dest / ZIP, "x") as archive:
        for name, data in sorted(files.items()):
            entry = ZipInfo(TAG + "/" + name, date_time=(2026, 12, 29, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data)
    for target, source in COPIES.items():
        (dest / target).write_bytes(files[source])
    sums = "".join(f"{digest((dest / f).read_bytes())}  {f}\n" for f in sorted([ZIP, *COPIES]))
    (dest / "SHA256SUMS").write_bytes(sums.encode())
    print(TAG, commit, len(files), "archive entries")
    print(sums, end="")


def check():
    data = json.loads((ROOT / "SOURCE.json").read_text(encoding="utf-8"))
    require(data["proof_revision"] == PIN and data["tag"] == TAG, "Different source edition")
    for name, expected in data["sha256"].items():
        file = (ROOT / name).resolve()
        require(file.is_relative_to(ROOT) and file.is_file() and digest(file.read_bytes()) == expected,
                f"Source mismatch in {name}")
    print("Checked", len(data["sha256"]), "source files from", data["commit"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="new directory for assets")
    mode.add_argument("--check", action="store_true", help="verify the extracted source inventory")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        make(args.out, args.revision)


if __name__ == "__main__":
    main()
