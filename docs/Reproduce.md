# Reproduce ConvexLean R33

The [toolchain file](../lean-toolchain) pins Lean 4.37.0. The
[Lake manifest](../lake-manifest.json) pins dependency revisions, and the
[acceptance record](../verification/acceptance.json) gives the expected compiler commit,
module count and audit size.

Use Linux with Git, Python 3.10 or newer, and Lean and Lake for the pinned
toolchain. Run the following commands from the repository root or extracted
source ZIP, with the relevant toolchain on your PATH.

~~~bash
mkdir -p .local/cache/mathlib .local/cache/lake .local/tmp
export XDG_CACHE_HOME="$PWD/.local/cache"
export MATHLIB_CACHE_DIR="$XDG_CACHE_HOME/mathlib"
export LAKE_CACHE_DIR="$XDG_CACHE_HOME/lake"
export TMPDIR="$PWD/.local/tmp"
lake exe cache get
python3 -B scripts/Verify-Release.py --lean "$(command -v lean)" --packages .lake/packages
~~~

The first setup may need to download pinned dependencies and mathlib build
artifacts. An already configured dependency directory can be supplied using
the same packages option. To choose a different build output location, pass a
new path with the verifier's output option. By default it writes to
the repository-local replay directory under .local/replay-r33.

The verifier checks the content hashes and pinned commits, builds all
1,276 project modules in a new output directory, and runs the
audit of 1,607 declarations plus both regressions.
An integrity-only check skips the build and needs only Python.

~~~bash
python3 -B scripts/Verify-Release.py --integrity-only
~~~

Published evidence is in the [build](../logs/clean-reproduction-r33/build.log),
[audit](../logs/clean-reproduction-r33/audit.log),
[Lean regression](../logs/clean-reproduction-r33/lean-regression.log) and
[Python regression](../logs/clean-reproduction-r33/python-regression.log) logs.
The [reproduction record](../verification/r33-clean-reproduction.json) includes their hashes.
The [scope report](ArXiv-v1-Coverage.md) gives the paper correspondence and the
assumptions of the formalized instruction-count model.
