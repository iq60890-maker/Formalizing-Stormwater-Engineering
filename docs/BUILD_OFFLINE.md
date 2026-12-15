# Building where the Lean and Mathlib download servers are blocked

Some cloud sandboxes block `release.lean-lang.org`, `cache.mathlib.org` and
`reservoir.lean-lang.org`, but allow `github.com` and `raw.githubusercontent.com`.

```bash
# 1. elan, without a default toolchain
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
sh elan-init.sh -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH

# 2. the toolchain from GitHub releases (needs zstd)
V=4.37.0-rc2
curl -sSfL -o lean.tar.zst \
  https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-linux.tar.zst
mkdir -p /opt/lean && tar --zstd -xf lean.tar.zst -C /opt/lean
elan toolchain link leanprover/lean4:v$V /opt/lean/lean-$V-linux
elan default leanprover/lean4:v$V

# 3. fetch dependencies; `lake update` tries `cache get` afterwards, which hangs
#    retrying the blocked host: stop it once .lake/packages/ is populated
lake update

# 4. build: compiles only the Mathlib files we import
lake build
```

On 4 cores, the first build of Mathlib's needed files takes roughly 20–40 minutes.
