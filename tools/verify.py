#!/usr/bin/env python3
"""Build the project from source, audit its axioms, and optionally replay proofs.

Run with lake env python3 tools/verify.py. Only the Python standard library is used.
The source scan is a guard for this repository's conventions, not a Lean parser.
The kernel checks and the printed statements serve different purposes.
"""

import argparse
import collections
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
VERSION = "4.36.0"
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
IMPORT = re.compile(r"^(?:public +)?import +([A-Za-z0-9_.]+) *$", re.M)
DECL = re.compile(r"^(theorem|lemma|structure|def|abbrev) +([A-Za-z0-9_']+)\b", re.M)
BLOCK = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|opaque|native_decide"
    r"|run_tac|implemented_by|elab|initialize|macro|syntax|extern)\b|^\s*#(?:eval|run|exit)\b", re.M
)
REPORT = re.compile(
    r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M
)


def need(condition, message):
    if not condition:
        raise SystemExit(message)


def scan():
    paths = [ROOT / "Goldbach.lean", *sorted((ROOT / "Goldbach").glob("*.lean"))]
    sources, graph, names = {}, {}, {}
    for path in paths:
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        data = path.read_text(encoding="utf8")
        text = re.sub(r"/-.*?-/|--[^\n]*", "", data, flags=re.S)
        need(not BLOCK.search(text), f"Check source for disallowed constructs in {name}")
        sources[name] = path
        graph[name] = []
        for module in IMPORT.findall(text):
            if module.startswith("Mathlib."):
                continue
            need(module.startswith("Goldbach."), f"Unexpected import {module}")
            graph[name].append(module)
        if name == "Goldbach":
            need(not DECL.search(text), "Goldbach.lean should contain imports only")
            continue
        need(re.findall(r"^namespace +(\S+)", text, re.M) == ["Goldbach"], name)
        decls = DECL.findall(text)
        need(decls, f"No visible declarations in {name}")
        for kind, item in decls:
            full = "Goldbach." + item
            need(full not in names, f"Duplicate declaration {full}")
            names[full] = (name, kind)
    order = list(graphlib.TopologicalSorter(graph).static_order())
    need(set(order) == set(sources), "Missing source for a local import")
    reachable = {"Goldbach"}
    for module in reversed(order):
        if module in reachable:
            reachable.update(graph[module])
    need(reachable == set(order), "Unreferenced local file")
    return [sources[module] for module in order], names


def export_and_check(out, env, names, args):
    stream = out / "Goldbach.ndjson"
    print("Exporting named declarations with their transitive dependencies", flush=True)
    with stream.open("wb") as handle:
        subprocess.run(["leanexport", "Goldbach", "--", *names], cwd=ROOT,
                       env=env, check=True, stdout=handle)
    need(stream.stat().st_size > 0, "Empty export")
    print("Export bytes", stream.stat().st_size, flush=True)
    config = out / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(stream),
        "permitted_axioms": sorted(ALLOWED),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
        "pp_to_stdout": True,
    }))
    cmds = {
        "nanoda": ["nanoda_bin", str(config)],
        "con-ron": ["con-ron", "--verified", "--jobs=3", str(stream)],
        "con-leche": ["con-leche", "--verified", "--jobs=3", str(stream)],
        "leanchecker": ["leanchecker", "--from-export", str(stream)],
    }
    for kernel in args.external:
        print("Checking export with", kernel, flush=True)
        subprocess.run(cmds[kernel], cwd=out, env=env, check=True)
        print("Accepted by", kernel, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Replay in a fresh Lean kernel")
    parser.add_argument("--report", type=Path, help="Write deterministic declaration metadata")
    parser.add_argument("--external", nargs="+", choices=["nanoda", "con-ron", "con-leche", "leanchecker"],
                        help="Check a dependency-closed export with the selected binaries")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    need(f"version {VERSION}," in version, "Unexpected toolchain version")
    need((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION, "Toolchain pin")
    need(f'rev = "{REV}"' in (ROOT / "lakefile.toml").read_text(), "Missing Mathlib pin")
    manifest = ROOT / "lake-manifest.json"
    if manifest.exists():
        entries = json.loads(manifest.read_text())["packages"]
        need([p.get("rev") for p in entries if p["name"] == "mathlib"] == [REV], "Mathlib revision")
    print("Mathlib pin", REV, flush=True)
    sources, names = scan()
    with tempfile.TemporaryDirectory(prefix="goldbach-") as tmp:
        out = Path(tmp).resolve()
        (out / "Goldbach").mkdir()
        env = os.environ.copy()
        old = env.get("LEAN_PATH", "").split(os.pathsep)
        paths = [str(Path(p).resolve()) for p in old if p]
        env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
        flags = ["lean", "-j2", "--tstack=131072", "-DautoImplicit=false",
                 "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
        files = {}
        for src in sources:
            relative = src.relative_to(ROOT)
            files[relative.as_posix()] = hashlib.sha256(src.read_bytes()).hexdigest()
            print("Compiling", relative, flush=True)
            subprocess.run([*flags, "-o", out / relative.with_suffix(".olean"), relative],
                           env=env, cwd=ROOT, check=True)
        audit = out / "Audit.lean"
        audit.write_text("import Goldbach\n" + "".join(f"#print axioms {n}\n" for n in names))
        result = subprocess.run([*flags, audit.name], cwd=out, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
        answers = REPORT.findall(result.stdout)
        need([n for n, _ in answers] == list(names), "Unexpected axiom output\n" + result.stdout)
        records, used = {}, set()
        for n, ax in answers:
            actual = {v.strip() for v in ax.split(",") if v.strip()}
            need(actual <= ALLOWED, "Unexpected axioms for " + n + " " + repr(actual))
            used.update(actual)
            records[n] = dict(module=names[n][0], kind=names[n][1], axioms=sorted(actual))
        counts = dict(collections.Counter(kind for _, kind in names.values()))
        print("Checked", len(names), "named declarations", counts, flush=True)
        print("Axioms used", sorted(used), flush=True)
        if args.replay:
            subprocess.run(["leanchecker", "--fresh", "-v", "Goldbach"], env=env, cwd=out, check=True)
            print("Fresh Lean replay passed", flush=True)
        if args.external:
            export_and_check(out, env, names, args)
        if args.report:
            report = dict(lean=VERSION, mathlib_pin=REV, sources=files, declarations=records,
                          counts=counts, axioms=sorted(used), fresh_replay=args.replay,
                          export_checks=args.external or [])
            args.report.write_text(json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2)
                                   + "\n", encoding="utf8")
        print("Verification complete", flush=True)


if __name__ == "__main__":
    main()
