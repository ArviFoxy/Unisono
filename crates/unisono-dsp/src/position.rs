// SPDX-License-Identifier: AGPL-3.0-only

//! Fixed-point stream `Position` and `Step` types re-exported from
//! [`unisono_core::timing`] so the regulator and resampler share one exact
//! representation.

pub use unisono_core::timing::{Position, Step};
