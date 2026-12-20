// SPDX-License-Identifier: AGPL-3.0-only

//! Declares `cfg(loom)` for `rustc --check-cfg`.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(loom)");
}
