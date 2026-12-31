#!/usr/bin/env python3
"""Verify the delivery and replay its clean Lean build and audit."""

import argparse
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
AUDIT_NAME = re.compile(r"^#print axioms (\S+)\s*$", re.MULTILINE)
AUDIT_RESULT = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)


def read_hashes(manifest):
    hashes = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise ValueError(f"Invalid SHA-256 entry in {manifest}")
        digest, name = match.groups()
        relative = PurePosixPath(name)
        if (not relative.parts or relative.is_absolute() or relative.as_posix() != name
                or ".." in relative.parts or "\\" in name or ":" in name or name in hashes):
            raise ValueError(f"Invalid or repeated path in {manifest}: {name}")
        hashes[name] = digest
    return hashes


def verify_hashes(directory, hashes):
    for name, expected in hashes.items():
        digest = hashlib.sha256()
        with (directory / name).open("rb") as entry:
            for chunk in iter(lambda: entry.read(1024 * 1024), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"SHA-256 mismatch: {directory / name}")


def package_libraries(packages):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    libraries = []
    for package in manifest["packages"]:
        checkout = packages / package["name"]
        actual = subprocess.check_output(
            ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
        ).strip()
        if actual != package["rev"]:
            raise ValueError(f"Dependency commit mismatch: {checkout} is at {actual}")
        subprocess.run(["git", "-C", str(checkout), "diff-index", "--quiet", "HEAD", "--"], check=True)
        library = checkout / ".lake" / "build" / "lib" / "lean"
        if library.is_dir():
            libraries.append(library)
        elif package["name"] == "mathlib":
            raise ValueError(f"Missing compiled dependency: {library}")
    return libraries


def run_logged(args, env, log):
    with log.open("wb") as out:
        result = subprocess.run(args, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f"Command failed ({result.returncode}). See {log}")


def verify_audit(source, log, allowed, count, namespace=""):
    expected = [namespace + name for name in AUDIT_NAME.findall(source.read_text(encoding="utf-8"))]
    claims = AUDIT_RESULT.findall(log.read_text(encoding="utf-8"))
    if len(expected) != count or len(set(expected)) != count or [name for name, _ in claims] != expected:
        raise ValueError(f"Audit output differs from the {count}-declaration list: {log}")
    for name, axioms in claims:
        found = {part.strip() for part in axioms.split(",") if part.strip()}
        if not found <= allowed:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(found - allowed)}")


def build_library(lean, module_paths, compiled, env, log):
    with log.open("wb") as out:
        for index, (module, source) in enumerate(module_paths, 1):
            target = (compiled / source).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            result = subprocess.run(
                [lean, str(source), "-o", str(target)], cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT
            )
            if result.returncode:
                raise ValueError(f"Build failed in {module}. See {log}")
            message = f"Checked {index}/{len(module_paths)} {module}"
            out.write((message + "\n").encode("utf-8"))
            out.flush()
            if index % 50 == 0 or index == len(module_paths):
                print(message, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integrity-only", action="store_true", help="Check delivered files without running Lean")
    parser.add_argument("--lean", default="lean", help="Lean binary or command")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages", help="Pinned Lake checkouts")
    parser.add_argument("--output", type=Path, help="New output directory for replay logs and any build files")
    args = parser.parse_args()

    acceptance = json.loads((ROOT / "verification" / "acceptance.json").read_text(encoding="utf-8"))
    release_hashes = read_hashes(ROOT / "SHA256SUMS.txt")
    verify_hashes(ROOT, release_hashes)
    frozen_hashes = read_hashes(ROOT / acceptance["source_manifest"])
    verify_hashes(ROOT, frozen_hashes)
    project_modules = runpy.run_path(str(ROOT / "scripts" / "Lake-Batches.py"))["project_modules"]
    module_paths = [(name, Path(*name.split(".")).with_suffix(".lean")) for name in project_modules(ROOT)]
    graph_paths = {path.as_posix() for _, path in module_paths}
    tree_paths = {path.relative_to(ROOT).as_posix() for path in (ROOT / "ConvexLean").rglob("*.lean")}
    if (len(module_paths) != acceptance["library_modules"] or graph_paths != tree_paths | {"ConvexLean.lean"}
            or graph_paths | {"Audit.lean"} != set(frozen_hashes)):
        raise ValueError("Library import closure differs from the accepted source manifest")
    print(f"Integrity verified: {len(release_hashes)} files, {len(module_paths)} Lean library modules.", flush=True)
    if args.integrity_only:
        return

    version = subprocess.check_output([args.lean, "--version"], text=True, cwd=ROOT).strip()
    if f'version {acceptance["lean_version"]},' not in version or f'commit {acceptance["lean_commit"]},' not in version:
        raise ValueError(f"Lean version or commit mismatch: {version}")
    libraries = package_libraries(args.packages.resolve())
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    output = (args.output or ROOT / ".local" / "replay-r33" / stamp).resolve()
    output.mkdir(parents=True, exist_ok=False)
    scratch = output / "tmp"
    scratch.mkdir()
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS="1", TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch), PYTHONDONTWRITEBYTECODE="1")
    compiled = output / "lean"
    compiled.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(str(path) for path in [compiled, *libraries])
    build_library(args.lean, module_paths, compiled, env, output / "build.log")

    allowed = set(acceptance["allowed_axioms"])
    audit_log = output / "audit.log"
    regression = ROOT / "tests" / "PolygonMonotoneRegression.lean"
    regression_log = output / "lean-regression.log"
    run_logged([args.lean, "Audit.lean"], env, audit_log)
    verify_audit(ROOT / "Audit.lean", audit_log, allowed, acceptance["audited_declarations"])
    run_logged([args.lean, str(regression.relative_to(ROOT))], env, regression_log)
    verify_audit(regression, regression_log, allowed, 6, namespace="ConvexLean.PolygonVisibility.MonotoneRegression.")
    run_logged([sys.executable, "-B", "tests/check_scan.py"], env, output / "python-regression.log")
    print(f'Audit verified {acceptance["audited_declarations"]} declarations. Both regressions passed. Logs: {output}')


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
