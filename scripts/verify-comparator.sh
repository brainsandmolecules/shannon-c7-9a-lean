#!/usr/bin/env bash
set -euo pipefail

# Judge Solution against Challenge the exact way PalomarSubmission/scripts/verify_submission.py
# does: export the closed dependency slices (including toolchain primitiveTargets) with
# `leanexport`, run `lake comparator` (Lean kernel only) on those exports, then replay
# `solution.export` sequentially through the mandatory second kernel `con-ron --jobs=2 --verified`
# and advisory `nanoda_bin` (2 threads).
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

workdir=$(mktemp -d "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -rf "$workdir"' EXIT

python3 - comparator.json "$prefix" "$workdir" <<'PY'
import json
import pathlib
import re
import sys

source, lean_prefix, workdir = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
if not isinstance(config, dict):
    raise SystemExit(f"error: {source} must contain one JSON object")
if "external_kernels" in config:
    raise SystemExit(f"error: {source}: external_kernels is not a submitter field")

# Read primitiveTargets from the toolchain's Lake/CLI/Check.lean (same logic as PalomarSubmission).
check_lean = lean_prefix / "src" / "lean" / "lake" / "Lake" / "CLI" / "Check.lean"
primitives = []
if check_lean.is_file():
    text = check_lean.read_text(encoding="utf-8")
    m = re.search(r"^def primitiveTargets[^\n]*\n(?P<body>.*?)^def ", text, re.MULTILINE | re.DOTALL)
    if m:
        body = re.sub(r"--[^\n]*", "", m.group("body"))
        lit = re.search(r"#\[(?P<items>[^\[\]]*)\]", body)
        if lit:
            for item in lit.group("items").split(","):
                item = item.strip()
                if not item:
                    continue
                nm = re.search(r"``([A-Za-z_][A-Za-z0-9_'.!?]*)", item)
                if nm:
                    primitives.append(nm.group(1))
print(f"Loaded {len(primitives)} primitiveTargets from {check_lean}")

axioms = list(config["permitted_axioms"])
builtin = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in axioms else []
targets = [*builtin, *config["theorem_names"], *axioms, *primitives, *config.get("definition_names", [])]
(workdir / "targets.txt").write_text("\n".join(targets) + "\n", encoding="utf-8")
(workdir / "challenge_module.txt").write_text(config["challenge_module"], encoding="utf-8")
(workdir / "solution_module.txt").write_text(config["solution_module"], encoding="utf-8")

# Lean-kernel-only comparator config (NanoDa and con-ron run sequentially in steps 3 & 4).
lean_only_cfg = dict(config)
lean_only_cfg["enable_nanoda"] = False
lean_only_cfg["external_kernels"] = {}
(workdir / "comparator-lean.json").write_text(json.dumps(lean_only_cfg, indent=2) + "\n", encoding="utf-8")

nanoda_cfg = {
    "use_stdin": False,
    "export_file_path": str((workdir / "solution.export").resolve()),
    "permitted_axioms": axioms,
    "unpermitted_axiom_hard_error": False,
    "num_threads": 2,
    "nat_extension": True,
    "string_extension": True,
}
(workdir / "nanoda.json").write_text(json.dumps(nanoda_cfg, indent=2) + "\n", encoding="utf-8")
PY

challenge_mod=$(cat "$workdir/challenge_module.txt")
solution_mod=$(cat "$workdir/solution_module.txt")
mapfile -t targets < "$workdir/targets.txt"

echo "==> [1/4] Exporting $challenge_mod and $solution_mod with leanexport (${#targets[@]} targets)..."
lake env "$prefix/bin/leanexport" "$challenge_mod" -- "${targets[@]}" > "$workdir/challenge.export"
lake env "$prefix/bin/leanexport" "$solution_mod" -- "${targets[@]}" > "$workdir/solution.export"
ls -lh "$workdir/challenge.export" "$workdir/solution.export"

echo "==> [2/4] Running lake comparator (Lean kernel only)..."
PATH="$prefix/bin:$PATH" lake comparator --config "$workdir/comparator-lean.json" \
  --challenge-from-export "$workdir/challenge.export" \
  --solution-from-export "$workdir/solution.export"

echo "==> [3/4] Replaying solution.export with mandatory second kernel con-ron (--jobs=2)..."
LEAN_STACK_SIZE_KB=262144 "$prefix/bin/con-ron" --jobs=2 --verified "$workdir/solution.export"

echo "==> [4/4] Replaying solution.export with advisory kernel nanoda_bin (2 threads)..."
if RUST_BACKTRACE=0 "$prefix/bin/nanoda_bin" "$workdir/nanoda.json"; then
  echo "nanoda_bin: PASSED"
else
  echo "nanoda_bin: advisory check returned non-zero (non-blocking under Palomar policy)"
fi

echo "==> Palomar-equivalent verification complete."
