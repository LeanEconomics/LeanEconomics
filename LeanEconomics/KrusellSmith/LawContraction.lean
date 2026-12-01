/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LeanEconomics.KrusellSmith.Contraction
import LeanEconomics.KrusellSmith.SequenceStateSynchronization

/-!
# The law of motion contracts when prices respond weakly to capital

Milestone LS4 of `LEE_MATCHING_PLAN.md`: Lee's uniform contraction (Definition 7) derived from
primitives, in the class of Track A (`Contraction.lean`, `κ < 1`).

**The distance.** `DistLE d ν ν'`: every bounded continuous test function that is `L`-Lipschitz
in assets (with any values across idiosyncratic states) integrates against `ν` and `ν'` to within
`L d` — the Wasserstein distance in assets, with households compared only within their
idiosyncratic state. Indicators of idiosyncratic states are `0`-Lipschitz, so `DistLE d ν ν'`
forces **the same idiosyncratic marginals** (`DistLE.initMass_eq`), hence the same labour path:
only capital feeds back into prices. Conversely the same marginals give `DistLE (2 assetCap)`
(`distLE_of_initMass_eq`), and `DistLE 0` gives `ν = ν'` (`DistLE.eq_of_zero`, Stone–Weierstrass:
the asset-Lipschitz functions are a point-separating subalgebra).

**The contraction** (`ContractionHyp.distLE_lawOfMotion`, stated in `SlopeContraction.lean` like
every theorem named from here on). Under Track A's hypotheses with
`κ < 1`, if `DistLE d ν ν'` then tomorrow's distributions satisfy `DistLE (r d)`, where

  `r = R̄ + G / (1 − κ)`,   `G = ℓ C + A / m`

(`lawRate`, `policyGain`). The steps: the two equilibrium capital paths are within
`d / (1 − κ)` in Track A's weighted norm (`eqPath_gap`); so the saving policies today differ by at
most `G d / (1 − κ)` (`recursivePolicy_gap`); and pushing forward moves the distance by the saving
slope `R̄` plus that policy gap. `r < 1` needs `R̄ < 1` — automatic in the `κ < 1` class with
Cobb–Douglas prices, where the capital share is tiny and `R ≈ 1 − δ` — and `G` small.

**Sequence state.** For a sequence-state equilibrium whose idiosyncratic marginals depend only on
today's aggregate shock (as in Krusell–Smith's design of the employment process):

* `IsSeqStateEquilibrium.distLE_of_agree`: **fading memory**, `DistLE (r ^ T · 2 assetCap)`
  between histories that agree over their last `T + 1` shocks;
* `IsSeqStateEquilibrium.distLE_run`: **burn-in** from any start with the right marginal;
* `IsSeqStateEquilibrium.seqPolicy_gap_of_agree`, `seqCapital_gap_of_agree`: **an explicit
  error bound for matched expectations** — saving differs by at most
  `G r ^ T 2 assetCap / (1 − κ)`;
* `IsSeqStateEquilibrium.eq_of_lawRate_lt_one`: **uniqueness** of the sequence-state equilibrium
  with given marginals when `r < 1`.

This file holds the distance and the constants `policyGain` and `lawRate`. The theorems on the
contraction and on the sequence state are the case `θ = R̄` (`ContractionHyp.toSlope`) of the
slope versions in `SlopeContraction.lean`.
-/

open Set Filter Topology BoundedContinuousFunction MeasureTheory

namespace LeanEconomics

namespace KrusellSmith

variable {Z E : Type*} [Fintype Z] [Fintype E]

namespace KSModel

variable {M : KSModel Z E}

/-! ### The asset-Lipschitz distance -/

/-- **`ν` and `ν'` are within `d`**: every bounded continuous function that is `L`-Lipschitz in
assets integrates to within `L d`. -/
def DistLE (d : ℝ) (ν ν' : Measure M.AState) : Prop :=
  ∀ L, 0 ≤ L → ∀ f : M.AState →ᵇ ℝ, AssetLip L f →
    |∫ x, f x ∂ν - ∫ x, f x ∂ν'| ≤ L * d

theorem DistLE.nonneg {d : ℝ} {ν ν' : Measure M.AState} (hd : DistLE d ν ν') : 0 ≤ d := by
  have := hd 1 zero_le_one M.assets assetLip_assets
  rw [one_mul] at this
  exact (abs_nonneg _).trans this

theorem assetLip_idioInd (e : E) : AssetLip 0 (M.idioInd e) := by
  intro a b i
  by_cases hi : i.idio = e
  · rw [M.idioInd_of_eq (x := (a, i)) hi, M.idioInd_of_eq (x := (b, i)) hi]
    simp
  · rw [M.idioInd_of_ne (x := (a, i)) hi, M.idioInd_of_ne (x := (b, i)) hi]
    simp

/-- **Within any distance, the idiosyncratic marginals agree.** -/
theorem DistLE.initMass_eq {d : ℝ} {ν ν' : Measure M.AState} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hd : DistLE d ν ν') : M.initMass ν = M.initMass ν' := by
  funext e
  have := hd 0 le_rfl (M.idioInd e) (assetLip_idioInd e)
  rw [zero_mul, integral_idioInd, integral_idioInd] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- **The same idiosyncratic marginals: within `2 assetCap`.** -/
theorem distLE_of_initMass_eq {ν ν' : Measure M.AState} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : M.initMass ν = M.initMass ν') :
    DistLE (2 * M.assetCap) ν ν' := by
  intro L hL f hf
  let a₀ : ↥(Icc (0 : ℝ) M.assetCap) := ⟨0, le_rfl, M.assetCap_pos.le⟩
  let g : M.AState →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f (a₀, x.2), f.continuous.comp (continuous_const.prodMk continuous_snd)⟩
  have hg : (g : M.AState → ℝ) = fun x => ∑ e, f (a₀, ⟨e⟩) * M.idioInd e x := by
    funext x
    exact M.eq_sum_idioInd (fun e => f (a₀, ⟨e⟩)) x
  have hgi : ∀ (μ : Measure M.AState) [IsFiniteMeasure μ],
      ∫ x, g x ∂μ = ∑ e, f (a₀, ⟨e⟩) * M.initMass μ e := by
    intro μ _
    rw [hg, integral_finsetSum _ fun e _ => ((M.idioInd e).integrable μ).const_mul _]
    exact Finset.sum_congr rfl fun e _ => by rw [integral_const_mul, integral_idioInd]; rfl
  have hfg : ∀ x : M.AState, ‖f x - g x‖ ≤ L * M.assetCap := by
    intro x
    rw [Real.norm_eq_abs]
    change |f (x.1, x.2) - f (a₀, x.2)| ≤ _
    refine (hf x.1 a₀ x.2).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have := x.1.2
    change |(x.1 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_of_nonneg this.1]
    exact this.2
  have hb : ∀ (μ : Measure M.AState) [IsProbabilityMeasure μ],
      |∫ x, (f x - g x) ∂μ| ≤ L * M.assetCap := by
    intro μ _
    have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hfg)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have e1 : ∀ (μ : Measure M.AState) [IsProbabilityMeasure μ],
      ∫ x, f x ∂μ = ∫ x, (f x - g x) ∂μ + ∑ e, f (a₀, ⟨e⟩) * M.initMass μ e := by
    intro μ _
    rw [integral_sub (f.integrable μ) (g.integrable μ), hgi μ]
    ring
  rw [e1 ν, e1 ν', h]
  have h1 := hb ν
  have h2 := hb ν'
  calc _ = |∫ x, (f x - g x) ∂ν - ∫ x, (f x - g x) ∂ν'| := by ring_nf
    _ ≤ |∫ x, (f x - g x) ∂ν| + |∫ x, (f x - g x) ∂ν'| := abs_sub _ _
    _ ≤ L * M.assetCap + L * M.assetCap := add_le_add h1 h2
    _ = L * (2 * M.assetCap) := by ring

variable (M) in
/-- **Bounded continuous functions Lipschitz in assets**, a subalgebra. -/
noncomputable def assetLipSubalgebra : StarSubalgebra ℝ (M.AState →ᵇ ℝ) where
  carrier := {f | ∃ L, 0 ≤ L ∧ AssetLip L f}
  mul_mem' := by
    rintro f g ⟨L, hL, hf⟩ ⟨L', hL', hg⟩
    refine ⟨‖f‖ * L' + ‖g‖ * L, add_nonneg (mul_nonneg (norm_nonneg _) hL')
      (mul_nonneg (norm_nonneg _) hL), fun a b i => ?_⟩
    change |f (a, i) * g (a, i) - f (b, i) * g (b, i)| ≤ _
    have e : f (a, i) * g (a, i) - f (b, i) * g (b, i)
        = f (a, i) * (g (a, i) - g (b, i)) + g (b, i) * (f (a, i) - f (b, i)) := by ring
    rw [e]
    have h1 : |f (a, i)| ≤ ‖f‖ := by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
    have h2 : |g (b, i)| ≤ ‖g‖ := by
      rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _
    have hd := abs_nonneg ((a : ℝ) - b)
    calc _ ≤ |f (a, i)| * |g (a, i) - g (b, i)| + |g (b, i)| * |f (a, i) - f (b, i)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ ‖f‖ * (L' * |(a : ℝ) - b|) + ‖g‖ * (L * |(a : ℝ) - b|) :=
          add_le_add (mul_le_mul h1 (hg a b i) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul h2 (hf a b i) (abs_nonneg _) (norm_nonneg _))
      _ = (‖f‖ * L' + ‖g‖ * L) * |(a : ℝ) - b| := by ring
  add_mem' := by
    rintro f g ⟨L, hL, hf⟩ ⟨L', hL', hg⟩
    refine ⟨L + L', add_nonneg hL hL', fun a b i => ?_⟩
    change |(f (a, i) + g (a, i)) - (f (b, i) + g (b, i))| ≤ _
    have e : (f (a, i) + g (a, i)) - (f (b, i) + g (b, i))
        = (f (a, i) - f (b, i)) + (g (a, i) - g (b, i)) := by ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf a b i) (hg a b i))
  algebraMap_mem' := by
    intro r
    refine ⟨0, le_rfl, fun a b i => ?_⟩
    change |r - r| ≤ _
    simp
  star_mem' := by
    intro f hf
    have : star f = f := by
      ext x
      simp
    rw [this]
    exact hf

theorem assetLipSubalgebra_separatesPoints :
    ((M.assetLipSubalgebra).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  have mem : ∀ f : M.AState →ᵇ ℝ, f ∈ M.assetLipSubalgebra →
      (f : M.AState → ℝ) ∈ ((fun g : C(M.AState, ℝ) => (g : M.AState → ℝ)) ''
        (((M.assetLipSubalgebra).map (toContinuousMapStarₐ ℝ)) : Set C(M.AState, ℝ))) :=
    fun f hf => ⟨toContinuousMapStarₐ ℝ f, ⟨f, hf, rfl⟩, rfl⟩
  by_cases ha : x.1 = y.1
  · have hi : x.2.idio ≠ y.2.idio := by
      intro he
      apply hxy
      rcases x with ⟨a, ⟨i⟩⟩
      rcases y with ⟨b, ⟨j⟩⟩
      simp only at ha he
      rw [ha, he]
    refine ⟨_, mem (M.idioInd x.2.idio) ⟨0, le_rfl, assetLip_idioInd _⟩, ?_⟩
    rw [M.idioInd_of_eq rfl, M.idioInd_of_ne (Ne.symm hi)]
    exact one_ne_zero
  · refine ⟨_, mem M.assets ⟨1, zero_le_one, assetLip_assets⟩, ?_⟩
    change (x.1 : ℝ) ≠ y.1
    exact fun h => ha (Subtype.ext h)

/-- **Asset-Lipschitz functions separate finite measures.** -/
theorem eq_of_forall_assetLip {ν ν' : Measure M.AState} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ L, 0 ≤ L → ∀ f : M.AState →ᵇ ℝ, AssetLip L f → ∫ x, f x ∂ν = ∫ x, f x ∂ν') :
    ν = ν' :=
  ext_of_forall_mem_subalgebra_integral_eq_of_polish assetLipSubalgebra_separatesPoints
    fun g ⟨L, hL, hg⟩ => h L hL g hg

/-- **Distance zero is equality.** -/
theorem DistLE.eq_of_zero {ν ν' : Measure M.AState} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hd : DistLE 0 ν ν') : ν = ν' :=
  eq_of_forall_assetLip fun L hL f hf => by
    have := hd L hL f hf
    rw [mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-! ### Distributions down the tree from two roots -/

variable (z₀ : Z)

/-- **Distributions from two roots drift apart by at most the gap from the root distance.** -/
theorem integral_nodeDist_sub_le_of_distLE (μ₀ μ₁ : Measure M.AState) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (K K' : List Z → ℝ × ℝ) (P : List Z → ℝ)
    (hP : ∀ h (x : M.AState),
      |M.policy z₀ K (x.1, ⟨x.2.idio, h⟩) - M.policy z₀ K' (x.1, ⟨x.2.idio, h⟩)| ≤ P h)
    {d₀ : ℝ} (h0 : DistLE d₀ μ₀ μ₁) :
    ∀ (h : List Z) {L : ℝ}, 0 ≤ L → ∀ {f : M.AState →ᵇ ℝ}, AssetLip L f →
      |∫ x, f x ∂(M.nodeDist z₀ μ₀ K h) - ∫ x, f x ∂(M.nodeDist z₀ μ₁ K' h)|
        ≤ L * gapFrom M.returnBound d₀ P h := by
  have : Nonempty Z := ⟨z₀⟩
  exact M.integral_nodeDist_sub_le_gapFrom z₀ M.returnBound_nonneg savingSlope_returnBound
    μ₀ μ₁ K K' P hP h0

/-! ### The contraction -/

namespace ContractionHyp

variable (H : M.ContractionHyp)
include H

/-- **The gain of today's saving in the distance between distributions** (per unit of the
capital-path gap). -/
noncomputable def policyGain : ℝ := H.ℓ * M.cashScale + H.A / H.m

/-- **The contraction rate of the law of motion.** -/
noncomputable def lawRate : ℝ := M.returnBound + H.policyGain / (1 - H.κ)

theorem policyGain_nonneg : 0 ≤ H.policyGain :=
  add_nonneg (mul_nonneg H.ℓ_nonneg M.cashScale_nonneg) (div_nonneg H.A_nonneg H.m_pos.le)

theorem lawRate_nonneg [Nonempty Z] (hκ : H.κ < 1) : 0 ≤ H.lawRate :=
  add_nonneg M.returnBound_nonneg (div_nonneg H.policyGain_nonneg (sub_pos.2 hκ).le)

theorem weighted_gapFrom [Nonempty Z] {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ h : List Z, H.lam ^ h.length * gapFrom M.returnBound d
        (fun h : List Z => c / H.lam ^ h.length) h
      ≤ d + H.lam * c / (1 - H.lam * M.returnBound) :=
  weighted_gapFrom_le H.lam_pos M.returnBound_nonneg H.lam_return_lt hc hd

end ContractionHyp

end KSModel

end KrusellSmith

end LeanEconomics
