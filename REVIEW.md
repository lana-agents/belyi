Independent review of lana-agents/belyi PR #89 at 3e1565f438bcf1a47a2503c713c6f21c9d40cdc8

## Findings

Scope: 7 files (workflow, 5 scripts, README); no `.lean` file changed; no sorry/axiom/native_decide applies. CI checks on the head are all green (build x2, import-order, changes, dry-run, verify). But green CI does not cover the bug below: `lake-cache-dry-run` and `lake-cache-verify` ran in 7s and 15s, so they skipped the real work. There is no cache for this lake-manifest.json yet and no release exists.

**Blocking bug:** `scripts/fetch-lake-cache.sh` line 136 is
`if [ -f "$f" ] ||; then own+=("$m"); else deps+=("$m"); fi`.
That is a bash syntax error (`bash -n` on the head file gives "syntax error near unexpected token `;'", rc=2). The whole script therefore fails to parse and never runs. In iut the line is `if [ -f "$f" ] || [ -f "Comparator/$f" ]; then`. The port deleted the second test but left the `||`. It should be `if [ -f "$f" ]; then`. After merge, `lake-cache-verify` on main and the dry-run on later PRs would fail, and agents could not use the cache.

Everything else compared with iut @82f5ee4 (diffed script by script):
- `lake-cache-key.sh` is byte-identical, so the key formula is the same (first 12 hex of sha256(lake-manifest.json + lean-toolchain)). `lake-cache-pack.sh` and `lake-cache-publish.sh` differ only in the word iut→belyi.
- Packing: everything in lake-manifest.json except mathlib and the packages in mathlib's own manifest. The packed set is belyi, oka and the other non-mathlib packages (heights, pi1 per the PR). `.trace`/`.hash` are included because the whole `.lake/build` dirs are tarred. Parts are split at 1900M, under 2 GiB. Releases: this key plus the 2 most recent others are kept, and older ones are deleted with `--cleanup-tag`.
- Default branch is `main`. The workflow's `refs/heads/main` conditions are correct.
- Security: only `lake-cache-publish` has `contents: write`; the top level stays `contents: read`. Actions are pinned by sha, same shas as iut. No untrusted input is interpolated into shell; the only `${{ }}` in `run:` is the cache key output.
- `check_root_imports.sh` was adapted correctly: 5-line header, no blank line after it, and Belyi.lean has exactly that header, so `tail -n +6` is right. The import-order job passes.
- The existing build and `--wfail` behaviour are kept (lean-action `build-args: --wfail` became an explicit `lake build --wfail`). The Actions cache is now managed explicitly (restore, always-save on main), same as iut.
- Minor, not blocking: iut also has `push: branches: [main]`, a weekly `schedule`, and a `concurrency` group; belyi's triggers still use `push:` for all branches and have no concurrency group. The PR does not claim to change this. Consider mentioning that it is left as is.

## Required changes
1. In `scripts/fetch-lake-cache.sh` line 136, fix the syntax error: `if [ -f "$f" ]; then own+=("$m"); else deps+=("$m"); fi`. Check with `bash -n scripts/*.sh`. Ideally also run `shellcheck`.
2. (Recommended) Add a `bash -n scripts/*.sh` step to the `import-order` job, or another job that is not skipped, so a parse error like this fails CI even when the cache is cold.

## Can only be verified after merge
The first main build has to finish and save the Actions cache. Then `lake-cache-publish` has to create the `lake-cache-<key>` release; the manifest and the parts must each stay under 2 GiB. `lake-cache-verify` must pass in `--strict` mode on a fresh runner. The dry-run on a later PR must exercise pack and fetch. `lake build --no-build` must succeed on main with the cache saved by the build job (needs a complete build within the 300 min limit).

## Summary for the manager (suggested PR description)
Ports iut's reviewed lake-cache CI (iut PR #41) to belyi. The build job manages the `.lake` Actions cache explicitly (restore, `lake build --wfail`, save on main). New jobs: `import-order`, `changes`, `lake-cache-dry-run`, `lake-cache-verify`, and `lake-cache-publish` (main only, the only job with `contents: write`), with actions pinned by sha. New scripts: `lake-cache-{key,pack,publish}.sh`, `fetch-lake-cache.sh` and `check_root_imports.sh`. Releases are `lake-cache-<12 hex>`, packing belyi, oka, heights and pi1 (everything except mathlib and its deps), in parts under 2 GiB, keeping 2 older releases. A README "For agents" section is added. No Lean code is changed. Not exercised before merge: the pack/publish/fetch path (no cache or release exists yet).

VERDICT: CHANGES NEEDED
