"""Produce paper 03 release assets from a commit, or check an unpacked archive."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
TAG = "classification-v2.0"
ZIP = TAG + "-sources.zip"
PIN = "d88f91ad8838a7aa5eb24b8310699d0a93ff367c"
COPIES = {"03-classification.pdf": "symmetric/paper/classification.pdf",
          "VERIFY.md": "symmetric/VERIFY.md"}
EXACT = ["verify/check_classification.py", "verify/audit_classification.py", "verify/check_global.py"]
PROOFS = ["symmetric/lean", "symmetric/exceptional.py", *EXACT] + [
    "symmetric/verify/" + name for name in [
        "check.py", "check_external_kernels.py", "ExportProject.lean", "ReviewClaims.lean",
        "cross_terms.py", "requirements.txt", "reader-routes.tsv", "statement-scope.tsv",
        "statement-sources.sha256"]]
# SHA-256 of sorted SHA256SUMS lines for the pinned proofs, tests and toolchain files.
PROOF_DIGEST = "69c96dcb01f3785dce4819aa3e125afc326c9b86666ae6342677882a5808ce5a"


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
    return files


def validate(sums):
    """Check the focused edition and its immutable mathematical subset, even without Git."""
    need = ["LICENSE", *PROOFS[1:], *COPIES.values(), "symmetric/paper/classification.tex",
            "symmetric/verify/paper.py", "symmetric/verify/bundle.py", "symmetric/STATEMENTS.md",
            "symmetric/CLAIMS.md", "symmetric/MANIFOLD.md", "symmetric/README.md",
            "symmetric/HYPOTHESES.md", "symmetric/verify/audit_export.py",
            "symmetric/verify/ReviewModels.lean", "symmetric/verify/ReviewApplications.lean"]
    require(len(sums) == 4034 and all(p in sums for p in need), "Incomplete source inventory")
    require(sum(p.startswith("symmetric/lean/PolarHeat/") and p.endswith(".lean")
                for p in sums) == 3997, "Module inventory changed")
    lines = "".join(f"{sums[p]}  {p}\n" for p in sorted(sums)
                    if p.startswith("symmetric/lean/") or p in PROOFS[1:])
    require(digest(lines.encode()) == PROOF_DIGEST, "Mismatch with cited proof revision")


def manifest(files, commit):
    sums = {p: digest(files[p]) for p in sorted(files)}
    validate(sums)
    return {"repository": "https://github.com/chcaru/heat-kernel-monotonicity",
            "tag": TAG, "commit": commit, "proof_revision": PIN,
            "guide": "symmetric/VERIFY.md",
            "sha256": sums}


def make(dest, revision):
    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    git("merge-base", "--is-ancestor", PIN, commit)
    require(not git("diff", "--name-only", PIN, commit, "--", *PROOFS),
            "Cited proofs or tests changed")
    files = sources(commit)
    files["SOURCE.json"] = (json.dumps(manifest(files, commit), indent=2) + "\n").encode()
    dest.mkdir(parents=True, exist_ok=False)
    # Stored entries avoid dependence on the host compression library.
    with ZipFile(dest / ZIP, "x") as archive:
        for name, data in sorted(files.items()):
            entry = ZipInfo(TAG + "/" + name, date_time=(2026, 12, 31, 0, 0, 0))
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
    validate(data["sha256"])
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
