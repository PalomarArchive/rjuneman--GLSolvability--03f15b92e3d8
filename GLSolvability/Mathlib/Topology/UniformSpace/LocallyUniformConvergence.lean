/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Locally uniform convergence along a subsequence

A candidate for `Mathlib/Topology/UniformSpace/LocallyUniformConvergence.lean`.

## Main results

* `TendstoLocallyUniformlyOn.comp_strictMono`: locally uniform convergence passes to
  subsequences.
-/

@[expose] public section

open Filter

/-- Taking a strictly increasing subsequence preserves locally uniform convergence. -/
theorem TendstoLocallyUniformlyOn.comp_strictMono {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {G : ℕ → α → β} {g : α → β} {s : Set α}
    (h : TendstoLocallyUniformlyOn G g atTop s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLocallyUniformlyOn (fun n ↦ G (φ n)) g atTop s := fun U hU x hx ↦
  let ⟨t, ht, h'⟩ := h U hU x hx
  ⟨t, ht, hφ.tendsto_atTop.eventually h'⟩
