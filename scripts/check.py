"""Verify the FourDimensions source snapshot and its built Lean modules.

Run after the two-target Lake build described in the README. No third-party
Python modules are required. Pass --replay to recheck each module in Lean's
kernel against its own imports.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN_SHA256 = "9d8dbaafd8f0e30f0fa748011166c62134dff0a02da623a18dcffb3f470a57f0"
PINS = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lakefile.toml": "bb0bda7e9a71f8ae335ecaeb03e21a658e1e297348cc09353061900c78fea7b2",
    "lake-manifest.json": "3bc5b5d59b3b4b1b55a480b59c477b5dbd9a94cb2bf7bcd14351f50334cb6c8a",
}

# The two probes run outside the library. Check both header parsers, then
# load each module with its private declarations and inspect axiom closures.
HEADERS = """module
import Lean
meta import Lean.Elab.ParseImportsFast
open Lean Elab Command

run_cmd do
  let production : Array Name := #[MODULE_LIST]
  for name in production do
    let path := name.toString.replace "." "/" ++ ".lean"
    let src ← IO.FS.readFile path
    let fast ← parseImports' src path
    let (imports, _, messages) ← parseImports src (some path)
    unless fast.isModule && !messages.hasErrors && fast.imports == imports do
      throwError "invalid or ambiguous module header in {path}"
    for dep in imports do
      unless dep.module == `Init ||
          (!dep.isMeta && ((`Mathlib).isPrefixOf dep.module || production.contains dep.module)) do
        throwError "forbidden import in {path}: {dep.module}"
  liftIO <| IO.println "Production imports OK"
"""

# Run this audit outside ordinary library compilation. Importing all declarations
# also exposes proofs and private constants for the transitive axiom check.
AUDIT = """
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let expected : Array Name := #[MODULE_LIST]
  let loaded := modules.filter fun n => (`FourDimensions).isPrefixOf n
  unless loaded.size == expected.size && expected.all loaded.contains do
    throwError "the compiled module set differs from the source tree"
  for name in expected do
    let path := System.FilePath.mk (".lake/build/lib/lean/" ++ name.toString.replace "." "/" ++ ".olean")
    unless (← IO.FS.realPath (← Lean.findOLean name)) == (← IO.FS.realPath path) do
      throwError "unexpected search path for {name}"
  let results : Array Name := #[
    `FourDimensions.exists_lipschitz_gradient,
    `FourDimensions.exists_operator,
    `FourDimensions.disk_inequalities,
    `FourDimensions.base_signs,
    `FourDimensions.profile_limits,
    `FourDimensions.model_signs,
    `FourDimensions.Internal.common_power_estimates,
    `FourDimensions.exists_rational_perturbation,
    `FourDimensions.common_threshold_revised]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut hits := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`FourDimensions).isPrefixOf modules[idx]! do continue
    count := count + 1
    if let .axiomInfo _ := info then throwError "project axiom {name}"
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial declaration {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "unexpected axiom dependency of {name}: {axioms}"
    if results.contains name then
      let .thmInfo _ := info | throwError "expected a theorem at {name}"
      hits := hits + 1
      liftIO <| IO.println s!"{name}  {axioms}"
  unless hits == results.size do throwError "missing result declarations"
  liftIO <| IO.println s!"Checked {hits} result entries, {count} declarations, {loaded.size} modules."
"""


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    require(path.resolve() == path, f"Unexpected symbolic link at {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    for name, expected in PINS.items():
        require(digest(ROOT / name) == expected, f"Unexpected change to {name}")

    # Hash names as well as contents. Sort by path components on all platforms.
    files = []
    for base, dirs, names in os.walk(ROOT):
        if Path(base) == ROOT:
            dirs[:] = [s for s in dirs if s not in (".lake", ".git")]
        for directory in dirs:
            path = Path(base) / directory
            require(not path.is_symlink(), f"Unexpected directory link at {path}")
        for name in names:
            if name.endswith(".lean"):
                files.append((Path(base) / name).relative_to(ROOT))
    files.sort(key=lambda p: p.parts)
    payload = "".join(f"{digest(ROOT / p)}  {p.as_posix()}\n" for p in files)
    require(len(files) == 372 and hashlib.sha256(payload.encode()).hexdigest() == LEAN_SHA256,
            "Lean sources differ from this release. Check file names, contents and LF endings.")
    return {".".join(p.with_suffix("").parts): p for p in files}


def run(*args, source=None):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    result = subprocess.run(args, cwd=ROOT, env=env, input=source, capture_output=True,
                            text=True, encoding="utf-8")
    if result.returncode or result.stderr:
        print(result.stdout, end="")
        print(result.stderr, end="", file=sys.stderr)
        raise SystemExit(f"Check failed while running {args[0]} (exit {result.returncode})")
    return result.stdout


def check_dependencies():
    compiler = run("lake", "--keep-toolchain", "env", "lean", "--githash").strip()
    require(compiler == "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
            f"Expected the Lean 4.35.0 compiler revision, got {compiler}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    for package in manifest["packages"]:
        directory = ROOT / manifest["packagesDir"] / package["name"]
        require(directory.resolve() == directory and (directory / ".git").exists(),
                f"Expected a local Git checkout at {directory}")
        git = ("git", "--no-optional-locks", "-C", str(directory))
        require(run(*git, "rev-parse", "HEAD").strip() == package["rev"],
                f"Revision mismatch in {directory}")
        require(not run(*git, "status", "--porcelain", "--untracked-files=no").strip(),
                f"Modified dependency in {directory}")


def objects(files):
    lib = ROOT / ".lake/build/lib/lean"
    expected = {lib / p.with_suffix(".olean") for p in files.values()}
    actual = set((lib / "FourDimensions").rglob("*.olean")) | set(lib.glob("FourDimensions.olean"))
    require(actual == expected, "Missing or stale project objects. Start from a fresh build.")
    snapshot = {}
    for base in expected:
        for suffix in ("", ".server", ".private"):
            path = Path(str(base) + suffix)
            require(path.is_file() and path.resolve() == path, f"Missing or linked object {path}")
            stat = path.stat()
            snapshot[path] = (stat.st_size, stat.st_mtime_ns)
    return snapshot


def check_results(files):
    names = ", ".join(chr(96) + name for name in files)
    lean = ("lake", "env", "lean", "--stdin")
    headers = run(*lean, source=HEADERS.replace("MODULE_LIST", names))
    require(headers.strip() == "Production imports OK", f"Header check failed\n{headers}")
    imports = "".join(f"import all {name}\n" for name in files)
    source = "module\nimport Lean\n" + imports + AUDIT.replace("MODULE_LIST", names)
    output = run(*lean, source=source)
    print(output, end="", flush=True)
    expected = "Checked 9 result entries, 2489 declarations, 372 modules."
    lines = output.splitlines()
    require(len(lines) == 10 and lines[-1] == expected, "Unexpected declaration coverage")
    entries = re.findall(r"`(FourDimensions[\w.]+)", AUDIT)
    results = {name for name in entries if name != "FourDimensions"}
    require(len(results) == 9, "Unexpected result list")
    for line in lines[:-1]:
        match = re.fullmatch(r"(FourDimensions[\w.]+)\s+#\[([^\]]+)\]", line)
        require(match and match[1] in results, f"Unexpected result line {line}")
        results.remove(match[1])
        require(sorted(match[2].split(", ")) == ["Classical.choice", "Quot.sound", "propext"],
                f"Unexpected axiom list in {line}")
    require(not results, "Missing result entries")


def check_replay(files):
    print("Replaying 372 modules against their imports. This may take several minutes.",
          flush=True)
    output = run("lake", "env", "leanchecker", "--verbose", "FourDimensions")
    seen = re.findall(r"^replaying (\S+)$", output, re.M)
    require(seen and sorted(seen) == sorted(files) and len(output.splitlines()) == len(seen),
            "Unexpected kernel replay coverage or diagnostic")
    print(f"Kernel replay passed for {len(seen)} modules.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also run Lean's kernel checker")
    args = parser.parse_args()
    files = inventory()
    check_dependencies()
    before = objects(files)
    status = run("lake", "--keep-toolchain", "--no-cache", "--no-build", "build",
                 "+FourDimensions", "+FourDimensions.Internal.Stage.Joint")
    jobs = re.fullmatch(r"All targets up-to-date \(([1-9]\d*) jobs\)\.", status.strip())
    require(jobs and int(jobs[1]) >= len(files),
            f"Unexpected Lake status\n{status}")
    print("Sources, dependency revisions and build freshness checked.", flush=True)
    check_results(files)
    if args.replay:
        check_replay(files)
    check_dependencies()
    require(inventory() == files and objects(files) == before, "Inputs changed during checking")
    print("FourDimensions verification passed.")


if __name__ == "__main__":
    main()
