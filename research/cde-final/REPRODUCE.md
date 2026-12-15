# Reproducing CDE-FINAL

Start at the repository root on `research/cde-01` in a clean checkout with Git history. The final directory is outside Lake’s default library glob. Building the library alone does not execute the research checks. The commands below use a POSIX shell unless marked PowerShell. Retain the committed lockfile. See [source pins](source_pins.json) for all 15 dependency revisions.

## Check the evidence before regeneration

With Python 3.10+ and Git, run `python research/cde-final/verify.py`. It hashes all committed research blobs except the manifest itself, verifies the upstream tree against the reference commit, checks the receipt coverage and matches the four Lean literals. Git blobs avoid checkout newline conversion differences. Use the exact branch commit being reviewed. The recorded receipts are evidence from one run, never a substitute for rerunning Lean.

## Install and run

Use Lean 4.36.0 via Elan or the [official release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), Node 24.24.0 and Python 3.12.10 for the closest match. Git, network access to the locked dependencies and space for the Lean and Mathlib caches are needed. No JS package install is required. Use a bounded worker or container. The successful Windows build used a maximum of five logical CPUs and an 18 GiB job commit limit. Single-word jobs used two logical CPUs, 6 GiB of job commit and a 1,200-second timeout for large inputs.

```sh
elan toolchain install leanprover/lean4:v4.36.0
export LEAN_NUM_THREADS=1
lean --version
lake --version
node research/cde-16/export-words.mjs
lake exe cache get
lake build
lake env lean -j 1 CDEBot/Audit.lean
lake env lean research/cde-16/Smoke.lean
lake env lean -j 1 -s 1048576 research/cde-16/Replay.lean
for f in Arithmetic Targets Sharing Transport Controls; do
  lake env lean -j 1 research/cde-final/$f.lean || exit 1
done
```

The full cache is optional. The measurement host downloaded the cache for imported modules, verified dependency HEADs, and built from a clean Git archive on a separate Windows drive. The CDE-16 harnesses import `CDEBot.Statements.Surface.Checker` directly. The previous import brought in the entire ground certificate installation. The decoding expression is unchanged. Expect three smoke lines, 15 batch lines, 124 upstream headlines, and 34 audited research statements. Errors are fatal. Upstream linter warnings were present.

The original `lake env lean research/cde-16/Replay.lean` run timed out at 240 seconds. `-s` sets thread stack size in KiB. Using 1,048,576 KiB and a 2,400-second timeout completed the batch. For a resource diagnostic, try `-s 524288` on a large word in a separate process. This produced a long `Wire.hexbytes` interpreter trace here. Limit the output retained. A resource exception is inconclusive about logical acceptance.

### Windows job limits and build recovery

`bounded.py` uses a Windows x64 Job Object to set logical CPU affinity, job commit and a wall timeout. The default offset is zero. `CDE_CPU_OFFSET` selects another contiguous CPU range on hosts with enough processors. Exit 124 denotes timeout. Peak job commit includes child processes. The working-set figure is for the direct executable only, so `lake` entries do not give the Lean child’s RSS. Use direct `lean` for that.

```powershell
$env:LEAN_NUM_THREADS = '2'
python research/cde-final/bounded.py 3600 18432 5 lake build
python research/cde-final/bounded.py 300 8192 2 lake env lean -j 1 CDEBot/Audit.lean
python research/cde-final/bounded.py 120 4096 2 lake env lean research/cde-16/Smoke.lean
python research/cde-final/bounded.py 2400 8192 2 lake env lean -j 1 -s 1048576 research/cde-16/Replay.lean
```

The first build pass had less job memory and three workers. Two read failures recovered under `LEAN_NUM_THREADS=1` with `lake build CDEBot.Lob.Scan CDEBot.Lob.Schemes`. For a Windows compiler stack overflow in `Arith.Template`, place a local copy of the TOML in the build root with one extra line at the end of its existing `[[lean_lib]]` section. This is the exact scratch-only workaround used here.

```powershell
$env:LEAN_NUM_THREADS = '1'
(Get-Content lakefile.toml -Raw) + 'weakLeanArgs = ["-s", "131072"]' | Set-Content lakefile.stack.toml
python research/cde-final/bounded.py 300 9216 2 lake -f lakefile.stack.toml build CDEBot.Arith.Template
```

Then rerun the normal build and standalone audit. Weak compiler arguments affect stack allocation without changing the logical definitions. Keep the scratch TOML outside the commit. [Build receipt](receipts/build.txt) is the end of the successful incremental run. [Diagnostics](receipts/diagnostics.json) summarize the failed pass.

## Discovery, expanded size and independent timing

Start with the exporter above. Use a clean `research/cde-16/generated/` so only the campaign files are present.

```sh
for name in eq-sym positive-factor-cancel fractional-generic homogeneous-fractional mp-fractional-generic-1-2; do
  node research/cde-final/generate.mjs "$name" || exit 1
done
python research/cde-final/verify.py --generated
node research/cde-final/history.mjs
```

The generator’s optional observer writes five variants for each of four goals. The ordinary exporter writes 15 selected pairs. The 70 entries in [GENERATED.sha256](GENERATED.sha256) cover both sets of pairs. This is distinct from the 70 variant checks in CDE-16, which are 14 goals times five serializations. The negative capped campaign emits no additional word. [sizes.mjs](sizes.mjs) inspects already checked words. Printed nodes include declaration bodies and argument syntax, counting each reference or hole once. Expanded nodes count repeated term/formula constructors in all line conclusions and non-variable scheme arguments, excluding declaration definitions and outer ends. `declarationBytes` counts D records inside the payload before outer hex wrapping. Uses are direct occurrences in fields or definitions. The model composes affine size functions of the argument sizes. It does not measure allocator traffic.

For one-word timing use `lake env lean -j 1 -s 1048576 --run research/cde-final/Measure.lean fractional-generic`. To obtain process RSS under Windows with the decompressed toolchain on PATH use the following PowerShell commands.

```powershell
$env:LEAN_NUM_THREADS = '1'
$env:LEAN_PATH = (lake env python -c "import os; print(os.getenv('LEAN_PATH'))")
python research/cde-final/bounded.py 1200 6144 2 lean -j 1 -s 1048576 --run research/cde-final/Measure.lean fractional-generic
```

Repeat with the labels in [measure.txt](receipts/measure.txt). That receipt gives exact timeouts, stack and affinity settings. The first cancellation observation used a 512 MiB stack. The separate matched series used 1 GiB for all six cases. The timer surrounds decode and exact equality, excluding file reads, list conversion and expected-end parsing. JS times include the multi-variant generator and its own replay controls. Machine load and scheduling varied. Read times as measurements, not acceptance thresholds.

## Historical replay and repository scope

[history.mjs](history.mjs) regenerates CDE-01–15 and checks split artifacts, reference results and manifests. CDE-05–07 floating weights use an absolute 10⁻⁵ tolerance. CDE-07–11 require exact reference objects, aggregate YES/NO/UNKNOWN counts, zero unsafe positives and zero false definitive negatives. CDE-11 also requires every paired decision to match. [The receipt](receipts/history.txt) reports changed fields and tuples in the order YES, NO, UNKNOWN, metered work. Do not compare all historical JSON byte for byte across engines.

The full PR keeps research files under `research/`. Earlier reports, protocols and test data are historical evidence. The small CDE-12/13/16 words and split model, certificate and ledger artifacts are intentional. The CDE-16 report links forward to the final status. Whitespace cleanup in two reports, one protocol and the compiler leaves the original frozen commits available. Bulk generated words, caches, toolchains, scratch configuration and raw stack dumps are excluded. No workflow or upstream source was changed.
