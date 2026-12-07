#!/usr/bin/env python3
"""Checks VeriFast's target-specific limit for read-only Relaxed atomic loads.

Each case verifies one function of atomic_relaxed_target.rs (the file header
plus the block after its "// case:" line) for a Rust target. An accepted case
must verify; a rejected case must fail because the load needs byte permission 1.
Anything else, such as a missing target library or a compiler error, fails.

Usage: check_atomic_relaxed_targets.py [path/to/verifast]
The targets must be installed: rustup target add i686-unknown-linux-gnu
riscv64gc-unknown-linux-gnu aarch64-apple-darwin arm64ec-pc-windows-msvc
"""
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = os.path.join(HERE, "atomic_relaxed_target.rs")

# (Rust target, VeriFast data model, case, Rust type of the operand, accepted)
CASES = [
    ("i686-unknown-linux-gnu", "ILP32", "u32", "u32", True),
    ("i686-unknown-linux-gnu", "ILP32", "usize", "usize", True),
    ("i686-unknown-linux-gnu", "ILP32", "u64", "u64", False),
    ("riscv64gc-unknown-linux-gnu", "LP64", "u64", "u64", True),
    ("riscv64gc-unknown-linux-gnu", "LP64", "ptr", "*mut u8", True),
    ("aarch64-apple-darwin", "LP64", "u64", "u64", True),
    ("arm64ec-pc-windows-msvc", "LLP64", "u32", "u32", False),
]


def split_cases(text):
    head, _, rest = text.partition("// case: ")
    body, _, tail = rest.partition("// end of cases")
    cases = {}
    for block in ("// case: " + body).split("// case: ")[1:]:
        name, _, code = block.partition("\n")
        cases[name.strip()] = code
    return head, cases, tail


def main():
    # The argument may be a bare name, looked up on PATH, or a path. The cases run
    # in a temporary directory, so the result is made absolute.
    requested = sys.argv[1] if len(sys.argv) > 1 else "verifast"
    found = shutil.which(requested)
    if not found:
        sys.exit("verifast not found: %s" % requested)
    verifast = os.path.abspath(found)
    head, cases, tail = split_cases(open(SOURCE).read())
    failures = 0
    with tempfile.TemporaryDirectory() as work:
        for target, model, case, rust_ty, accepted in CASES:
            path = os.path.join(work, "atomic_relaxed_target_%s.rs" % case)
            with open(path, "w") as f:
                f.write(head + cases[case] + tail)
            cmd = [verifast, "-target", model, "-rustc_args", "--target " + target,
                   "-allow_dead_code", os.path.basename(path)]
            run = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
            out = run.stdout + run.stderr
            right_model = "(%s))" % model in out
            if accepted:
                ok = run.returncode == 0 and "0 errors found" in out and right_model
                expected = "verifies"
            else:
                chunk = "No matching heap chunks: [_]std::intrinsics::atomic_points_to<%s>(p, 1, _)" % rust_ty
                ok = run.returncode != 0 and chunk in out
                expected = "needs byte permission 1"
            print("%s %-28s %-5s %-6s %s" % ("ok  " if ok else "FAIL", target, model, case, expected))
            if not ok:
                failures += 1
                print("  " + " ".join(cmd))
                print("  " + "\n  ".join(out.strip().splitlines()[-8:]))
    if failures:
        sys.exit("%d of %d cases failed" % (failures, len(CASES)))
    print("All %d cases passed." % len(CASES))


if __name__ == "__main__":
    main()
