import PaperVerify.RLMRemMain

/-! # cor:rem (conditional form for the class `InZ(μ,Q)`)

From `∫h'² = -∫h h''` and `|h''| ≤ 2Q`: `‖h'‖² ≤ 2Q‖h‖`, hence
`‖R‖²_Y ≤ 4Q·C·‖h‖³`, i.e. `‖R‖_{Y_n} ≤ A ‖h‖^{3/2}_{L²}` (exponent `κ = 3/2`, coming from the
`C²` bound of the class; the paper's `κ = 2 - 1/s` uses the `H^s` bound, see `cor_rem_Hs`, `cor_rem_W`, `cor_rem_V`). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

/-- `∫h² ≤ 2Q √(∫h²)` and `∫h'² ≤ 2Q √(∫h²)` -/
lemma L2_D2_le :
    (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) ≤ 2 * Q * Real.sqrt (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) ∧
    (∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2) ≤ 2 * Q * Real.sqrt (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) := by
  set L2 := ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2
  have hL1 : ∫ t in (0:ℝ)..1, |hd M M' t| ≤ Real.sqrt L2 :=
    Real.le_sqrt_of_sq_le (L1_sq_le (M := M) (M' := M'))
  have hQ := hZ.hQ
  have hhd : ∀ x ∈ Icc (0:ℝ) 1, |hd M M' x| ≤ 2 * Q := by
    intro x hx
    simp only [hd]
    calc |M'.q x - M.q x| ≤ |M'.q x| + |M.q x| := abs_sub _ _
      _ ≤ Q + Q := add_le_add (hZ'.b0 x hx) (hZ.b0 x hx)
      _ = 2 * Q := by ring
  have hhd2 : ∀ x ∈ Icc (0:ℝ) 1, |M'.q2 x - M.q2 x| ≤ 2 * Q := by
    intro x hx
    calc |M'.q2 x - M.q2 x| ≤ |M'.q2 x| + |M.q2 x| := abs_sub _ _
      _ ≤ Q + Q := add_le_add (hZ'.b2 x hx) (hZ.b2 x hx)
      _ = 2 * Q := by ring
  have hca : Continuous fun x => |hd M M' x| := (continuous_hd M M').abs
  constructor
  · calc L2 = ∫ x in (0:ℝ)..1, hd M M' x ^ 2 := (intervalIntegral_eq_Ioc' _).symm
      _ ≤ ∫ x in (0:ℝ)..1, 2 * Q * |hd M M' x| :=
          intervalIntegral.integral_mono_on zero_le_one (((continuous_hd M M').pow 2).intervalIntegrable _ _)
            ((continuous_const.mul hca).intervalIntegrable _ _) fun x hx => by
              rw [← sq_abs]; nlinarith [hhd x hx, abs_nonneg (hd M M' x)]
      _ = 2 * Q * ∫ x in (0:ℝ)..1, |hd M M' x| := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr
  · -- integration by parts
    have hc2 : ContinuousOn (fun x => M'.q2 x - M.q2 x) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact M'.hc2.sub M.hc2
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := hd M M') (v := hd1 M M') (u' := hd1 M M') (v' := fun x => M'.q2 x - M.q2 x)
      (continuous_hd M M').continuousOn (continuous_hd1 M M').continuousOn
      (fun x _ => hasDerivAt_hd M M' x)
      (fun x hx => by
        have hx' : x ∈ Ioo (0:ℝ) 1 := by simpa using hx
        exact (M'.hd2 x hx').sub (M.hd2 x hx'))
      ((continuous_hd1 M M').intervalIntegrable _ _) hc2.intervalIntegrable
    have h0 : hd M M' 0 = 0 := by simp [hd, M.h0 0 (by simp), M'.h0 0 (by simp)]
    rw [hd_one, h0, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
    have e : ∫ x in (0:ℝ)..1, hd1 M M' x ^ 2 = -∫ x in (0:ℝ)..1, hd M M' x * (M'.q2 x - M.q2 x) := by
      rw [hparts, neg_neg]; exact intervalIntegral.integral_congr fun x _ => by ring
    rw [← intervalIntegral_eq_Ioc', e]
    calc -∫ x in (0:ℝ)..1, hd M M' x * (M'.q2 x - M.q2 x)
        ≤ |∫ x in (0:ℝ)..1, hd M M' x * (M'.q2 x - M.q2 x)| := neg_le_abs _
      _ ≤ ∫ x in (0:ℝ)..1, |hd M M' x * (M'.q2 x - M.q2 x)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ x in (0:ℝ)..1, 2 * Q * |hd M M' x| := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_
            ((continuous_const.mul hca).intervalIntegrable _ _) fun x hx => ?_
          · exact ((continuous_hd M M').continuousOn.mul hc2).abs.intervalIntegrable
          · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hhd2 x hx) (abs_nonneg _)
      _ = 2 * Q * ∫ x in (0:ℝ)..1, |hd M M' x| := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr

omit hZ hZ' in
/-- **cor:rem** (class `InZ(μ,Q)`, exponent `κ = 3/2`):
`∫_0^K min(1,k⁻²)|R(k)|² ≤ 4Q·C·‖h‖³_{L²}`, i.e. `‖R‖_{Y_n} ≤ A ‖h‖^{3/2}_{L²}` for every band. -/
theorem cor_rem : ∀ M M' : Med, M.InZ μ Q → M'.InZ μ Q → ∀ K : ℝ,
    ∫ k in Ioc 0 K, omg k * ‖Rem M M' k‖ ^ 2 ≤ 4 * Q * cRem μ Q *
      (Real.sqrt (∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2)) ^ 3 := by
  intro M M' hZ hZ' K
  have hmain := (thm_rem M M' hZ hZ' K).2
  obtain ⟨h1, h2⟩ := L2_D2_le hZ hZ'
  obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hN⟩ := consts_nonneg hZ hZ'
  have hμ := hZ.hμ; have hQ := hZ.hQ
  change ∫ k in Ioc 0 K, omg k * ‖Rem M M' k‖ ^ 2 ≤ 4 * Q * cRem μ Q *
    (Real.sqrt (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2)) ^ 3
  change _ ≤ cRem μ Q * (((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) +
    ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2) * ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) at hmain
  set L2 := ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2
  set D2 := ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2
  have hL2 : 0 ≤ L2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hC : 0 ≤ cRem μ Q := by
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hc0 : 0 < c0 μ Q := lt_min hμ (by positivity)
    unfold cRem cLow cSmall cLarge; positivity
  have hs : Real.sqrt L2 ^ 2 = L2 := Real.sq_sqrt hL2
  refine hmain.trans ?_
  calc cRem μ Q * ((L2 + D2) * L2) ≤ cRem μ Q * ((2 * Q * Real.sqrt L2 + 2 * Q * Real.sqrt L2) * L2) := by
        gcongr
    _ = 4 * Q * cRem μ Q * (Real.sqrt L2 * L2) := by ring
    _ = 4 * Q * cRem μ Q * Real.sqrt L2 ^ 3 := by
        rw [show Real.sqrt L2 ^ 3 = Real.sqrt L2 * Real.sqrt L2 ^ 2 by ring, hs]
end PaperVerify.RLM
