#!/usr/bin/env python3
"""Build the library's project modules in dependency order with bounded Lake batches."""

from pathlib import Path
import os
import re
import subprocess
import sys


PROJECT_IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?(ConvexLean(?:\.\w+)*)\b", re.MULTILINE)


def project_modules(root: Path) -> list[str]:
    ordered: list[str] = []
    visited: set[str] = set()
    visiting: set[str] = set()

    def visit(name: str) -> None:
        if name in visited:
            return
        if name in visiting:
            raise ValueError(f"Cyclic import in {name}")
        visiting.add(name)
        source = root.joinpath(*name.split(".")).with_suffix(".lean")
        for dependency in PROJECT_IMPORT.findall(source.read_text(encoding="utf-8-sig")):
            visit(dependency)
        visiting.remove(name)
        visited.add(name)
        ordered.append(name)

    visit("ConvexLean")
    return ordered


def build(lake: str, options: list[str]) -> int:
    targets = [f"+{module}" for module in project_modules(Path.cwd())]
    batch_size = 8
    for start in range(0, len(targets) - 1, batch_size):
        batch = targets[start : min(start + batch_size, len(targets) - 1)]
        result = subprocess.run([lake, *options, "--fail-fast", "build", *batch], check=False)
        if result.returncode:
            return result.returncode
    return subprocess.run([lake, *options, "--fail-fast", "build", targets[-1]], check=False).returncode


def check_library(lean: str, output: Path) -> int:
    output.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join((str(output), env["LEAN_PATH"]))
    root = Path.cwd()
    modules = project_modules(root)
    for i, module in enumerate(modules, 1):
        relative = Path(*module.split("."))
        source = relative.with_suffix(".lean")
        target = (output / relative).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([lean, str(source), "-o", str(target)], env=env, check=False)
        if result.returncode:
            return result.returncode
        print(f"Checked {i}/{len(modules)} {module}", flush=True)
    return 0


if __name__ == "__main__":
    if sys.argv[1] == "--check-library":
        raise SystemExit(check_library(sys.argv[2], Path(sys.argv[3])))
    raise SystemExit(build(sys.argv[1], sys.argv[2:]))
