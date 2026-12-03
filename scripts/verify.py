"""Build the project, replay its declarations and validate every documented axiom list."""
import hashlib
import os
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
LOGS = ROOT / "logs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")


def run(args, log, env):
    print(" ".join(args), file=log, flush=True)
    proc = subprocess.run(args, cwd=FORMAL, env=env, stdout=log, stderr=subprocess.STDOUT)
    print(f"exit {proc.returncode}", file=log, flush=True)
    if proc.returncode:
        raise SystemExit(f"{args[0]} failed; see {log.name}")


def main():
    LOGS.mkdir(exist_ok=True)
    (LOGS/"verification.txt").unlink(missing_ok=True)
    env = os.environ.copy()
    if not shutil.which("lake", path=env.get("PATH")):
        env["PATH"] = str(Path.home()/".elan"/"bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "3")
    sources = sorted([*FORMAL.glob("*.lean"), *(FORMAL/"Fibers").glob("*.lean")])
    for src in sources:
        if BANNED.search(src.read_text()):
            raise SystemExit(f"Disallowed declaration or tactic in {src.name}")
    print("Rebuilding the project and checking its axioms", flush=True)
    with (LOGS/"build.log").open("w") as log:
        run(["lean","--version"], log, env)
        run(["lake","--version"], log, env)
        # Name the root package explicitly so cached dependency builds are preserved.
        run(["lake","clean","modularFibers"], log, env)
        run(["lake","build","Fibers"], log, env)
    with (LOGS/"axioms.log").open("w") as log:
        run(["lake","env","lean","Audit.lean"], log, env)
    audit = (LOGS/"axioms.log").read_text()
    expected = re.findall(r"^#print axioms (\S+)$", (FORMAL/"Audit.lean").read_text(), re.M)
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
    independent = re.findall(r"'([^']+)' does not depend on any axioms", audit)
    found = {name:{a.strip() for a in axs.split(",") if a.strip()} for name, axs in entries}
    found.update({name:set() for name in independent})
    if set(expected) != set(found):
        raise SystemExit(f"Audit entries differ: {set(expected).symmetric_difference(found)}")
    for name, axioms in found.items():
        if not axioms <= ALLOWED:
            raise SystemExit(f"Unexpected axioms in {name}: {axioms-ALLOWED}")
    with (LOGS/"kernel-replay.log").open("w") as log:
        run(["lake","env","leanchecker","-v","Fibers"], log, env)
    replay = (LOGS/"kernel-replay.log").read_text()
    wanted = {"Fibers"} | {"Fibers."+p.stem for p in (FORMAL/"Fibers").glob("*.lean")}
    checked = set(re.findall(r"^replaying (\S+)$", replay, re.M))
    if checked != wanted:
        raise SystemExit(f"Kernel replay coverage differs: {checked.symmetric_difference(wanted)}")
    with (LOGS/"kernel-fresh.log").open("w") as log:
        run(["lake","env","leanchecker","--fresh","-v","Fibers"], log, env)
    with (LOGS/"verification.txt").open("w") as log:
        print(f"PASS: {len(wanted)} project modules rebuilt and kernel-replayed.", file=log)
        print("PASS: umbrella module and its imported declarations replayed into a fresh environment.", file=log)
        print(f"PASS: {len(found)} named axiom lists checked against {', '.join(sorted(ALLOWED))}.", file=log)
        print("PASS: source token scan.", file=log)
        for src in sorted(sources+[FORMAL/"lean-toolchain",FORMAL/"lake-manifest.json",FORMAL/"lakefile.toml"]):
            print(hashlib.sha256(src.read_bytes()).hexdigest(), src.relative_to(FORMAL), file=log)
    print((LOGS/"verification.txt").read_text().split("PASS: source token scan.")[0].strip())


if __name__ == "__main__":
    main()
