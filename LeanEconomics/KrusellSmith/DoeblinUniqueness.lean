/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LeanEconomics.KrusellSmith.MinMPCSmallShare

/-!
# Exactly one equilibrium without the Krusell–Smith employment design

The uniqueness theorems of `EmploymentMarginals.lean` and `MinMPCSmallShare.lean` use the
Krusell–Smith design only to give two equilibria the same employment marginal at every history.
That needs much less: the marginals of every sequence-state equilibrium move by the same exogenous
chain (`IsSeqStateEquilibrium.initMass_cons`), so if every transition probability is at least
`ε > 0` the gap between two equilibria's marginals shrinks by `1 − |E| ε` each period back, and
over an infinite past it is zero (`IsSeqStateEquilibrium.initMass_eq_of_minor`, an instance of
`marginals_eq_of_minor`). The marginals may
depend on the whole history.

* **`minor_smallShare_existsUnique_seqStateEquilibrium`**: CRRA, clamped Cobb–Douglas, `δ > 0`,
  transitions bounded below: exactly one sequence-state equilibrium for small shares;
* **`minor_minMPC_smallShare_existsUnique_seqStateEquilibrium`**: the same for `0 ≤ δ < 1` with
  `(β (1 − δ))^{1/γ} < 1 − δ`, and **`minor_zeroDepreciation_…`** at `δ = 0`.
-/

open Set Filter Topology MeasureTheory

namespace LeanEconomics

namespace KrusellSmith

variable {Z E : Type*} [Fintype Z] [Fintype E]

namespace KSModel

variable {M : KSModel Z E} {μ μ' : History Z → ProbabilityMeasure M.AState}

/-- **Two sequence-state equilibria have the same employment marginals at every history**, when
every transition probability is at least `ε > 0`. -/
theorem IsSeqStateEquilibrium.initMass_eq_of_minor (hμ : M.IsSeqStateEquilibrium μ)
    (hμ' : M.IsSeqStateEquilibrium μ') {ε : ℝ} (hε : 0 < ε)
    (hminor : ∀ z z' e e', ε ≤ M.idioProb z z' e e') (ω : History Z) :
    M.initMass (μ ω : Measure M.AState) = M.initMass (μ' ω : Measure M.AState) :=
  marginals_eq_of_minor (m := fun ω => M.initMass (μ ω : Measure M.AState))
    (m' := fun ω => M.initMass (μ' ω : Measure M.AState)) M.idioProb_sum hε hminor
    (fun _ => M.initMass_nonneg _) (fun _ => M.initMass_nonneg _) (fun _ => M.sum_initMass _)
    (fun _ => M.sum_initMass _) hμ.initMass_eq_sum_tail hμ'.initMass_eq_sum_tail ω

end KSModel

variable [Nonempty Z] [Nonempty E] (V : KSEnvironment Z E) (T : CobbDouglas Z) {γ : ℝ}
  (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) (hminor : ∀ z z' e e', ε ≤ V.idioProb z z' e e')
include hε hminor

/-- **Exactly one sequence-state equilibrium for small capital shares** (`δ > 0`), with
transitions bounded below and marginals free to depend on the history. -/
theorem minor_smallShare_existsUnique_seqStateEquilibrium (hδ : 0 < T.depreciation) :
    ∃ α₀ > 0, ∀ α (h0 : 0 < α), α < α₀ → ∃ hα : α < 1,
      ∃! μ : History Z → ProbabilityMeasure (crraModel V (T.withShare α h0 hα) hγ).AState,
        (crraModel V (T.withShare α h0 hα) hγ).IsSeqStateEquilibrium μ := by
  obtain ⟨α₀, hα₀, h⟩ := smallShare_contraction V T hγ hδ
  refine ⟨α₀, hα₀, fun α h0 hα => ?_⟩
  obtain ⟨h1, -, H, hκ, hr⟩ := h α h0 hα
  refine ⟨h1, ?_⟩
  obtain ⟨μ, hμ⟩ := (crraModel V (T.withShare α h0 h1) hγ).exists_seqStateEquilibrium
  refine ⟨μ, hμ, fun μ' hμ' => ?_⟩
  exact (hμ.eq_of_lawRate_lt_one H hκ hr hμ'
    (hμ.initMass_eq_of_minor hμ' hε hminor)).symm

/-- **Exactly one sequence-state equilibrium for small capital shares**, minimal-MPC version:
`0 ≤ δ < 1` with `(β (1 − δ))^{1/γ} < 1 − δ`, transitions bounded below. -/
theorem minor_minMPC_smallShare_existsUnique_seqStateEquilibrium (hδ1 : T.depreciation < 1)
    (hgap : (V.discount * (1 - T.depreciation)) ^ (1 / γ) < 1 - T.depreciation) :
    ∃ α₀ > 0, ∀ α (h0 : 0 < α), α < α₀ → ∃ hα : α < 1,
      ∃! μ : History Z → ProbabilityMeasure (crraModel V (T.withShare α h0 hα) hγ).AState,
        (crraModel V (T.withShare α h0 hα) hγ).IsSeqStateEquilibrium μ := by
  obtain ⟨α₀, hα₀, h⟩ := minMPC_smallShare V T hγ hδ1 hgap
  refine ⟨α₀, hα₀, fun α h0 hα => ?_⟩
  obtain ⟨h1, S, hκ, hr⟩ := h α h0 hα
  refine ⟨h1, ?_⟩
  obtain ⟨μ, hμ⟩ := (crraModel V (T.withShare α h0 h1) hγ).exists_seqStateEquilibrium
  refine ⟨μ, hμ, fun μ' hμ' => ?_⟩
  exact (S.eq_of_rate_lt_one hκ hμ hr hμ' (hμ.initMass_eq_of_minor hμ' hε hminor)).symm

/-- **Zero depreciation**, transitions bounded below: exactly one sequence-state equilibrium for
small capital shares. -/
theorem minor_zeroDepreciation_smallShare_existsUnique_seqStateEquilibrium
    (hδ : T.depreciation = 0) :
    ∃ α₀ > 0, ∀ α (h0 : 0 < α), α < α₀ → ∃ hα : α < 1,
      ∃! μ : History Z → ProbabilityMeasure (crraModel V (T.withShare α h0 hα) hγ).AState,
        (crraModel V (T.withShare α h0 hα) hγ).IsSeqStateEquilibrium μ := by
  refine minor_minMPC_smallShare_existsUnique_seqStateEquilibrium V T hγ hε hminor
    (by rw [hδ]; norm_num) ?_
  rw [hδ, sub_zero, mul_one]
  exact Real.rpow_lt_one V.discount_pos.le V.discount_lt_one (by positivity)

end KrusellSmith

end LeanEconomics
