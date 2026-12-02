/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LeanEconomics.OLG.LowerSandwich
import LeanEconomics.Analysis.PowerMean

/-!
# The constraint-incidence bound

`LowerSandwich` carries the *minimum* earnings across all remaining ages and reaches about thirty
per cent of the truth. The reason it stops there is visible in its statement: a household that
drew the minimum forever really would consume that little. What is wanted is a bound carrying the
earnings the household actually expects, and the obstruction is the borrowing constraint, since a
constrained household consumes its cash on hand and commands none of its future earnings.

This file carries both at once. Human wealth is accumulated by the **risk-adjusted** expectation,
the power mean with exponent `-μ` that the Euler equation itself produces, and then **capped**
state by state at the level the borrowing constraint permits:

  `H_0 = 0`,
  `H_{k+1}(z) = min ( M^z_{-μ}(y_w + H_k(w)) / R , (1/κ_{k+1} - 1) y_z )`

(`riskHumanWealth`), with `κ` the finite-horizon propensity of `LifeCycle`. The bound is then

  `κ_k (m + H_k(z)) ≤ c_k(a, z)`   (`riskHumanWealth_le_stageConsumption`, in `AssetIncidence`),

and the cap is exactly the constraint's incidence: it binds in the low-earnings states, where a
household at zero assets is against the limit, and is slack everywhere else.

## What it is worth

At Aiyagari's calibration, in the first period of a sixty-period life
(\texttt{numerics/incidence.m}): the cap binds at the two lowest earnings states and nowhere else,
and the bound reaches

* `1.000` of the truth at the constrained corner, where it is exact;
* `0.877` of the truth at zero wealth in the highest earnings state, against `0.295` for the
  minimum-earnings bound;
* `0.83`--`0.89` across the middle and high earnings states.

So the consumption bound is now within about twelve per cent where it matters, against a factor of
three before, and it never exceeds the truth anywhere on the grid. It is the sharpest bound in the
development, and the mechanism is the one the numerical sections identified: the constraint acts
through where it binds, and bounding its incidence is what carries expected earnings into the
bound.

The propensity bound of `MPCBound` is not improved by it, because that bound is driven by the
worst earnings state next period, which is exactly where the cap binds.
-/

open Set BoundedContinuousFunction

namespace LeanEconomics

/-! ### Two facts about the power mean -/

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {p : ℝ}

theorem powerMean_const (hp : p ≠ 0) (hw1 : ∑ i, w i = 1) {a : ℝ}
    (ha : 0 < a) : powerMean w p (fun _ => a) = a := by
  have hrw : ∑ i, w i * a ^ p = a ^ p := by
    rw [← Finset.sum_mul, hw1, one_mul]
  simp only [powerMean, hrw]
  rw [← Real.rpow_mul ha.le, mul_one_div_cancel hp, Real.rpow_one]

/-- **Shifting every coordinate by a constant raises the mean by at least that constant.** The
power mean with a negative exponent is concave and homogeneous of degree one, hence
superadditive, and the mean of a constant is that constant. -/
theorem powerMean_add_const_le (hp : p < 0) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) {c : ℝ} (hc : 0 ≤ c) :
    powerMean w p x + c ≤ powerMean w p (fun i => x i + c) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  have hp0 : p ≠ 0 := ne_of_lt hp
  have h2x : ∀ i, 0 < 2 * x i := fun i => by linarith [hx i]
  have hcst : ∀ _ : ι, (0 : ℝ) < 2 * c := fun _ => by linarith
  have hconc := powerMean_concave (w := w) (p := p) hp hw hw1 h2x hcst
    (θ := 1 / 2) (φ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h1 : powerMean w p (fun i => 2 * x i) = 2 * powerMean w p x :=
    powerMean_smul hp0 (by norm_num) hw hw1 hx
  have h2 : powerMean w p (fun _ : ι => 2 * c) = 2 * c := by
    have := powerMean_const (w := w) (p := p) hp0 hw1 (a := 2 * c) (by linarith)
    simpa using this
  have h3 : (fun i => 1 / 2 * (2 * x i) + 1 / 2 * (2 * c)) = fun i => x i + c := by
    funext i; ring
  rw [h1, h2, h3] at hconc
  linarith

namespace IncomeFluctuation

variable {Z : Type*} [Fintype Z] [Nonempty Z] [TopologicalSpace Z] [DiscreteTopology Z]
variable {assetCap : ℝ} (P : IncomeFluctuation Z 0 assetCap)

/-- **Risk-adjusted human wealth, capped by the constraint's incidence.** -/
noncomputable def riskHumanWealth (γ : ℝ) : ℕ → Z → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun z => min
      (powerMean (P.transitionMatrix z) (-γ)
        (fun w => P.income w + riskHumanWealth γ k w) / (1 + P.interest))
      ((1 / P.stageMPC γ (k + 1) - 1) * P.income z)

theorem riskHumanWealth_succ (γ : ℝ) (k : ℕ) (z : Z) :
    P.riskHumanWealth γ (k + 1) z = min
      (powerMean (P.transitionMatrix z) (-γ)
        (fun w => P.income w + P.riskHumanWealth γ k w) / (1 + P.interest))
      ((1 / P.stageMPC γ (k + 1) - 1) * P.income z) := rfl

theorem riskHumanWealth_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hβ : 0 < (P.discount : ℝ)) (k : ℕ)
    (z : Z) : 0 ≤ P.riskHumanWealth γ k z := by
  have hR : (0 : ℝ) < 1 + P.interest := P.interest_gt_neg_one
  induction k generalizing z with
  | zero => exact le_rfl
  | succ k ih =>
    rw [riskHumanWealth_succ]
    refine le_min ?_ ?_
    · refine div_nonneg ?_ hR.le
      refine (powerMean_pos (P.transitionMatrix_nonneg z) (P.transitionMatrix_sum z) ?_).le
      intro v
      have h1 : 0 < P.income v := lt_of_lt_of_le P.minIncome_pos (P.minIncome_le v)
      have h2 := ih v
      linarith
    · have hκ1 := P.stageMPC_le_one hγ0 hβ (k + 1)
      have hκ0 := P.stageMPC_pos hγ0 hβ (k + 1)
      have hy : 0 < P.income z := lt_of_lt_of_le P.minIncome_pos (P.minIncome_le z)
      have hinv : 1 ≤ 1 / P.stageMPC γ (k + 1) := by
        rw [le_div_iff₀ hκ0]; linarith
      nlinarith

/-- **The cap is necessary, not conservative.** Wherever a household at zero assets is against
the borrowing limit, every affine lower bound of the form `κ_k (m + H)` valid at that state must
obey the cap. So `riskHumanWealth` is the largest human wealth any bound of this shape may claim,
and the bound of Theorem `riskHumanWealth_le_stageConsumption` (in `AssetIncidence`) cannot be
sharpened within the affine class: a sharper bound must let human wealth depend on assets, which
needs a lower bound on the household's own asset path. -/
theorem cap_necessary_of_corner {γ : ℝ} (k : ℕ) (z : Z) {H : ℝ}
    (hκ : 0 < P.stageMPC γ k) (hcorner : P.stagePolicy k (0, z) = 0)
    (hbound : P.stageMPC γ k * (P.resources (0, z) + H) ≤ P.stageConsumption k z 0) :
    H ≤ (1 / P.stageMPC γ k - 1) * P.income z := by
  have hres : P.resources (0, z) = P.income z := P.resources_zero rfl z
  have hc : P.stageConsumption k z 0 = P.resources (0, z) - P.stagePolicy k (0, z) := rfl
  rw [hcorner, sub_zero, hres] at hc
  rw [hres, hc] at hbound
  have hdiv : P.income z + H ≤ P.income z / P.stageMPC γ k := by
    rw [le_div_iff₀ hκ]; linarith [hbound]
  have he : (1 / P.stageMPC γ k - 1) * P.income z
      = P.income z / P.stageMPC γ k - P.income z := by field_simp
  rw [he]; linarith

end IncomeFluctuation

end LeanEconomics
