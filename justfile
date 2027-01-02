# The targets other than the host's that every crate must compile for.
targets := "aarch64-apple-darwin aarch64-unknown-linux-musl armv7-unknown-linux-gnueabi x86_64-unknown-linux-musl"

# List the recipes.
default:
    @just --list

# Everything that continuous integration runs.
check: sizes format-check lint test targets realtime cost prove translation-check unified-eval-check pdfs-check pdfs

# No tracked file in the repository is larger than a megabyte.
sizes:
    @git ls-files -z | xargs -0 sh -c 'large=0; for f in "$@"; do [ -f "$f" ] || continue; n=$(wc -c < "$f"); if [ "$n" -gt 1048576 ]; then echo "too large: $f ($n bytes)"; large=1; fi; done; exit $large' _

# The documents written in LaTeX. Each is kept in the repository as a PDF
# next to its source.
documents := "docs/specification docs/star-and-peer-analysis"

# Build each document as a PDF and copy it next to its source. Each PDF
# records the SHA-256 of its source. The build fails on any LaTeX warning,
# such as a line that runs into the margin.
pdfs:
    for doc in {{ documents }}; do \
      name=$(basename "$doc"); \
      latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="target/pdfs/$name" -usepretex='\def\sourcehash{'"$(sha256sum "$doc.tex" | cut -d' ' -f1)"'}' "$doc.tex" || exit 1; \
      ! grep -E "Warning|Overfull|Underfull" "target/pdfs/$name/$name.log" || exit 1; \
      cp "target/pdfs/$name/$name.pdf" "$doc.pdf" || exit 1; \
    done

# Each PDF in the repository is built from its current source.
pdfs-check:
    @for doc in {{ documents }}; do pdfinfo "$doc.pdf" | grep -q "$(sha256sum "$doc.tex" | cut -d' ' -f1)" || { echo "$doc.pdf is not built from the current $doc.tex: run just pdfs"; exit 1; }; done

# Rewrite the Rust sources in the standard format.
format:
    cargo fmt --all
    cargo fmt --manifest-path tools/realtime-check/Cargo.toml
    cargo fmt --manifest-path tools/realtime-audio/Cargo.toml

format-check:
    cargo fmt --all --check
    cargo fmt --manifest-path tools/realtime-check/Cargo.toml --check
    cargo fmt --manifest-path tools/realtime-audio/Cargo.toml --check

lint:
    cargo clippy --workspace --all-targets -- -D warnings
    cargo clippy --package unisono --features pipewire --all-targets -- -D warnings
    cargo clippy --package unisono --features alsa --all-targets -- -D warnings
    cargo clippy --package unisono --all-features --all-targets -- -D warnings
    cargo clippy --manifest-path tools/realtime-check/Cargo.toml --lib --release --target-dir target/tools -- -D warnings
    cargo clippy --manifest-path tools/realtime-audio/Cargo.toml --lib --release --target-dir target/tools -- -D warnings

test: interleavings
    cargo test --workspace --exclude unisono-sim
    just rust-integration

# Production engines, wire bytes, and audio on deterministic test fixtures.
rust-integration:
    cargo test --package unisono-sim
    cargo run --quiet --package unisono-sim --example star -- --smoke > /dev/null

# Check the ring between threads under every interleaving of its two threads.
interleavings:
    RUSTFLAGS="--cfg loom" CARGO_TARGET_DIR=target/loom cargo test --package unisono-runtime --lib --release ring::

# Compile every crate for every target platform. The crates for PipeWire and
# ALSA build against the system's libraries and are left out; the program
# does not need them. On musl the C runtime is linked statically by default,
# and a shared library cannot be built that way, so the C interface, which
# is also built as a shared library, is checked there with the C runtime
# linked dynamically.
targets:
    for target in {{ targets }}; do cargo check --workspace --exclude unisono-pipewire --exclude unisono-alsa --exclude unisono-c --target "$target" || exit 1; done
    for target in {{ targets }}; do case "$target" in *-musl) RUSTFLAGS="${RUSTFLAGS:-} -C target-feature=-crt-static" cargo check --package unisono-c --target "$target" || exit 1 ;; *) cargo check --package unisono-c --target "$target" || exit 1 ;; esac; done

# Fetch Aeneas and build the translator from Rust to Lean (slow the first time).
proof-tools:
    tools/proof-tools.sh build

# Translate the core to Lean (skipped when crates/unisono-core is unchanged).
translate: proof-tools
    tools/extract.sh

# Check the proofs against a fresh or up-to-date translation of the core.
prove: translate
    tools/lean-build.sh --lake exe cache get
    tools/lean-build.sh

# Exercise the native Lean trace scorer and the complete event scheduler.
unified-eval-check:
    tools/lean-build.sh unified-eval
    LEAN_ABORT_ON_PANIC=1 lean/.lake/build/bin/unified-eval --self-test
    LEAN_ABORT_ON_PANIC=1 lean/.lake/build/bin/unified-eval --proof-prior --runs 1 --warm 1 --seconds 1 --drain 1
    # Check indexed packet exchanges and the physical inventory test without a controller.
    LEAN_ABORT_ON_PANIC=1 lean/.lake/build/bin/unified-eval --proof-prior --world-only --seed 9 --runs 1 --warm 2 --history 0 --seconds 1 --drain 3
    # The scored prefix includes original packets sent during warm-up.
    LEAN_ABORT_ON_PANIC=1 lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi --seed 9 --runs 1 --warm 2 --history 0 --seconds 1 --drain 3 --windows

# Evaluate the Lean translation on the inputs the Rust was run on, and compare.
translation-check: translate
    mkdir -p target
    cargo run --quiet --package translation-check > target/translation-check.txt
    tools/lean-check.sh --run lean/TranslationCheck.lean ../target/translation-check.txt

# Inspect the machine code of the functions that run on real-time threads:
# no kernel entry, no allocator, no panic.
realtime:
    tools/realtime.sh

# Count the instructions of the real-time functions on the inputs that cost
# most, against their budgets, and time them.
cost:
    cargo run --quiet --release --package cycle-cost

# The tests against a running PipeWire, in the container of
# containers/audio. Needs docker; continuous integration runs it too.
pipewire:
    tools/container.sh audio tools/pipewire-test.sh

# The tests of the ALSA device, against the device that PipeWire gives ALSA
# programs, in the container of containers/audio. Needs docker; continuous
# integration runs it too.
alsa:
    tools/container.sh audio tools/alsa-test.sh

# Hold the dependencies against deny.toml: known vulnerabilities, licences
# and sources. Needs cargo-deny; continuous integration runs it too.
dependencies:
    cargo deny check
    cargo deny --manifest-path tools/realtime-check/Cargo.toml check
    cargo deny --manifest-path tools/realtime-audio/Cargo.toml check

