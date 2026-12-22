import PaperVerify.IM2SharpHs
import PaperVerify.IM2SharpH4

/-! # thm:global — two-point stability with defect `K^{-3/2} ‖q̃ - q‖_{C²}`

`‖q̃ - q‖₂ ≤ Cs' ‖F(q̃) - F(q)‖_{Y_K} + C K^{-3/2} ‖q̃ - q‖_{C²}` for `q, q̃` in the class.

Route.  The paper proves the tail bound `|u(0,k)| ≤ C|k|^{-1}‖h‖_{C²}` by integrating `h/P` by
parts twice (Step 3).  Here the theorem is obtained from `sharp_phys` (the squared estimate
behind thm:sharp, which uses the same two-media representation, Steps 1, 2 and 4) and the
elementary interpolation `‖h'‖₂² = -∫ h h'' ≤ ‖h‖₂ ‖h''‖_∞` (`h = h' = 0` at the endpoints):
`K^{-2}‖h'‖² ≤ ε‖h‖² + C K^{-4}‖h‖²_{C²}`, which even gives `K^{-2}` in place of `K^{-3/2}`.
The statement is the one of the paper. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- absorption for thm:global (real numbers) -/
theorem global_absorb {C1 C2 C3 : ℝ} (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) :
    ∃ Cs C : ℝ, 0 ≤ Cs ∧ 0 ≤ C ∧ ∀ X Y2 H S K : ℝ, 0 ≤ X → 0 ≤ Y2 → 0 ≤ S → X ≤ S ^ 2 →
      H ≤ S * Real.sqrt X → 1 ≤ K →
      X ≤ C1 * Y2 + C2 / K * X + C3 / K ^ 2 * (X + H) →
      Real.sqrt X ≤ Cs * Real.sqrt Y2 + C * K ^ (-(3:ℝ) / 2) * S := by
  obtain ⟨K0, hK01, hK04⟩ : ∃ K0 : ℝ, 1 ≤ K0 ∧ 4 * (C2 + C3) ≤ K0 :=
    ⟨max 1 (4 * (C2 + C3)), le_max_left _ _, le_max_right _ _⟩
  have hK0pos : 0 < K0 := lt_of_lt_of_le one_pos hK01
  have hK0r : 0 ≤ K0 ^ ((3:ℝ) / 2) := Real.rpow_nonneg hK0pos.le _
  refine ⟨Real.sqrt (2 * C1), Real.sqrt 2 * C3 + K0 ^ ((3:ℝ) / 2), Real.sqrt_nonneg _,
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h3) hK0r, ?_⟩
  intro X Y2 H S K hX hY hS hXS hH hK hmain
  have hK0 : 0 < K := by linarith
  have hx0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hxx : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have hKr : 0 < K ^ (-(3:ℝ) / 2) := Real.rpow_pos_of_pos hK0 _
  have hT1 : 0 ≤ Real.sqrt (2 * C1) * Real.sqrt Y2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hT2 : 0 ≤ Real.sqrt 2 * C3 * K ^ (-(3:ℝ) / 2) * S :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h3) hKr.le) hS
  have hT3 : 0 ≤ K0 ^ ((3:ℝ) / 2) * K ^ (-(3:ℝ) / 2) * S :=
    mul_nonneg (mul_nonneg hK0r hKr.le) hS
  by_cases hKK : K0 ≤ K
  · -- large `K`
    have hK2 : K ≤ K ^ 2 := by nlinarith
    have ha : C2 / K + C3 / K ^ 2 ≤ 1 / 4 := by
      have e1 : C3 / K ^ 2 ≤ C3 / K := div_le_div_of_nonneg_left h3 hK0 hK2
      have e2 : (C2 + C3) / K ≤ 1 / 4 := by rw [div_le_iff₀ hK0]; linarith
      have e3 : (C2 + C3) / K = C2 / K + C3 / K := add_div _ _ _
      linarith
    have ht0 : 0 ≤ C3 / K ^ 2 := div_nonneg h3 (by positivity)
    have hb : C3 / K ^ 2 * H ≤ C3 / K ^ 2 * (S * Real.sqrt X) :=
      mul_le_mul_of_nonneg_left hH ht0
    have hc : C3 / K ^ 2 * (S * Real.sqrt X) ≤ X / 4 + (C3 / K ^ 2 * S) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt X / 2 - C3 / K ^ 2 * S)]
    have hd : (C2 / K + C3 / K ^ 2) * X ≤ 1 / 4 * X := mul_le_mul_of_nonneg_right ha hX
    have hX2 : X ≤ 2 * C1 * Y2 + 2 * (C3 / K ^ 2 * S) ^ 2 := by
      have : X ≤ C1 * Y2 + (C2 / K + C3 / K ^ 2) * X + C3 / K ^ 2 * H := by
        calc X ≤ _ := hmain
          _ = _ := by ring
      linarith
    have hq0 : 0 ≤ C3 / K ^ 2 * S := mul_nonneg ht0 hS
    have e4 : Real.sqrt (2 * (C3 / K ^ 2 * S) ^ 2) = Real.sqrt 2 * (C3 / K ^ 2 * S) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hq0]
    have e5 : Real.sqrt (2 * C1 * Y2) = Real.sqrt (2 * C1) * Real.sqrt Y2 :=
      Real.sqrt_mul (by positivity) _
    have hpow : (K ^ 2)⁻¹ ≤ K ^ (-(3:ℝ) / 2) := by
      have h := Real.rpow_le_rpow_of_exponent_le hK (show (-(2:ℝ)) ≤ -(3:ℝ) / 2 by norm_num)
      rwa [Real.rpow_neg hK0.le, Real.rpow_two] at h
    have hfin : C3 / K ^ 2 * S ≤ C3 * K ^ (-(3:ℝ) / 2) * S := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h3) hS
    calc Real.sqrt X ≤ Real.sqrt (2 * C1 * Y2 + 2 * (C3 / K ^ 2 * S) ^ 2) :=
          Real.sqrt_le_sqrt hX2
      _ ≤ Real.sqrt (2 * C1 * Y2) + Real.sqrt (2 * (C3 / K ^ 2 * S) ^ 2) :=
          sqrt_add_le (by positivity) (by positivity)
      _ = Real.sqrt (2 * C1) * Real.sqrt Y2 + Real.sqrt 2 * (C3 / K ^ 2 * S) := by rw [e4, e5]
      _ ≤ Real.sqrt (2 * C1) * Real.sqrt Y2 + Real.sqrt 2 * (C3 * K ^ (-(3:ℝ) / 2) * S) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hfin (Real.sqrt_nonneg _))
      _ ≤ _ := by linarith
  · -- small `K`
    have hxS : Real.sqrt X ≤ S := by
      calc Real.sqrt X ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hXS
        _ = S := Real.sqrt_sq hS
    have h1' : 1 ≤ K0 ^ ((3:ℝ) / 2) * K ^ (-(3:ℝ) / 2) := by
      rw [show -(3:ℝ) / 2 = -((3:ℝ) / 2) by ring, Real.rpow_neg hK0.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hK0 _), one_mul]
      exact Real.rpow_le_rpow hK0.le (not_le.1 hKK).le (by norm_num)
    have h2' : S ≤ K0 ^ ((3:ℝ) / 2) * K ^ (-(3:ℝ) / 2) * S := le_mul_of_one_le_left hS h1'
    linarith

/-- `‖h'‖² = -∫ h h''` for `h h' = 0` at the endpoints -/
lemma int_deriv_sq_eq {h h1 h2 : ℝ → ℝ} (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h (h1 x) x)
    (hd1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h1 (h2 x) x) (hc : ContinuousOn h (Icc 0 1))
    (hc1 : ContinuousOn h1 (Icc 0 1)) (hc2 : ContinuousOn h2 (Icc 0 1))
    (h0 : h 0 = 0) (h1' : h 1 = 0) :
    ∫ x in (0:ℝ)..1, h1 x ^ 2 = -∫ x in (0:ℝ)..1, h x * h2 x := by
  have hdd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => h x * h1 x) (h1 x ^ 2 + h x * h2 x) x :=
    fun x hx => ((hd x hx).mul (hd1 x hx)).congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun x => h1 x ^ 2) volume 0 1 :=
    (hc1.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x => h x * h2 x) volume 0 1 :=
    (hc.mul hc2).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hc.mul hc1) hdd
    (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hftc' : (∫ x in (0:ℝ)..1, h1 x ^ 2) + ∫ x in (0:ℝ)..1, h x * h2 x =
      h 1 * h1 1 - h 0 * h1 0 := hftc
  rw [h0, h1', zero_mul, zero_mul, sub_self] at hftc'
  linarith

/-- **thm:global** on the `C³` class `InZ μ Q`: for `S ≥ ‖q̃ - q‖_{C²[0,1]}`,
`‖q̃ - q‖₂ ≤ Cs' (∫_1^K |F(q̃) - F(q)|²/k²)^{1/2} + C K^{-3/2} S`. -/
theorem thm_global {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    ∃ Cs C : ℝ, 0 ≤ Cs ∧ 0 ≤ C ∧ ∀ M M' : Med, M.InZ μ Q → M'.InZ μ Q → ∀ S : ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |M'.q x - M.q x| ≤ S ∧ |M'.q2 x - M.q2 x| ≤ S) →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2) +
          C * K ^ (-(3:ℝ) / 2) * S := by
  obtain ⟨C1, C2, C3, h1, h2, h3, HP⟩ := sharp_phys hμ hQ
  obtain ⟨Cs, C, hCs, hC, HA⟩ := global_absorb h1 h2 h3
  refine ⟨Cs, C, hCs, hC, fun M M' hZ hZ' S hS K hK => ?_⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩).1
  have hhc : Continuous fun x => M'.q x - M.q x := M'.qc.sub M.qc
  have hh1c : Continuous fun x => M'.q1 x - M.q1 x := M'.hc1.sub M.hc1
  have hh2c : ContinuousOn (fun x => M'.q2 x - M.q2 x) (Icc 0 1) := M'.hc2.sub M.hc2
  have hd0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => M'.q x - M.q x) (M'.q1 x - M.q1 x) x :=
    fun x _ => (M'.hd x).sub (M.hd x)
  have hd1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => M'.q1 x - M.q1 x) (M'.q2 x - M.q2 x) x :=
    fun x hx => (M'.hd2 x hx).sub (M.hd2 x hx)
  have hz : ∀ t, t ∉ Ioo (0:ℝ) 1 → (fun x => M'.q x - M.q x) t = 0 := fun t ht => by
    simp [M.h0 t ht, M'.h0 t ht]
  have hmain := HP M M' hZ hZ' (fun x => M'.q x - M.q x) (fun x => M'.q1 x - M.q1 x) hhc hz
    hh1c.continuousOn hd0 K hK
  have e : ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q (fun x => M'.q x - M.q x) k‖ ^ 2 / k ^ 2 =
      ∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2 := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le hK] at hk
    have hk0 : k ≠ 0 := by linarith [hk.1]
    simp only [Fdat_sub_eq_Udat hZ hZ' hk0]
  rw [e] at hmain
  have hX0 : 0 ≤ ∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2 := int_sq_nonneg _
  have hY0 : 0 ≤ ∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2 :=
    intervalIntegral.integral_nonneg hK fun k _ => by positivity
  -- `X ≤ S²`
  have hXS : ∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2 ≤ S ^ 2 := by
    have := intervalIntegral.integral_mono_on zero_le_one
      ((hhc.pow 2).intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := S ^ 2)) fun x hx => (show (M'.q x - M.q x) ^ 2 ≤ S ^ 2 by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS x hx).1 2)
    simpa using this
  -- `H ≤ S √X`
  have hH : ∫ x in (0:ℝ)..1, (M'.q1 x - M.q1 x) ^ 2 ≤
      S * Real.sqrt (∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2) := by
    rw [int_deriv_sq_eq hd0 hd1 hhc.continuousOn hh1c.continuousOn hh2c (hz 0 (by simp))
      (hz 1 (by simp)), ← intervalIntegral.integral_neg]
    have hi : IntervalIntegrable (fun x => -((M'.q x - M.q x) * (M'.q2 x - M.q2 x))) volume 0 1 :=
      ((hhc.continuousOn.mul hh2c).neg).intervalIntegrable_of_Icc zero_le_one
    calc ∫ x in (0:ℝ)..1, -((M'.q x - M.q x) * (M'.q2 x - M.q2 x))
        ≤ ∫ x in (0:ℝ)..1, S * |M'.q x - M.q x| := by
          refine intervalIntegral.integral_mono_on zero_le_one hi
            ((continuous_const.mul hhc.abs).intervalIntegrable _ _) fun x hx => ?_
          have a := (hS x hx).2
          have b := neg_abs_le ((M'.q x - M.q x) * (M'.q2 x - M.q2 x))
          rw [abs_mul] at b
          have c : |M'.q x - M.q x| * |M'.q2 x - M.q2 x| ≤ |M'.q x - M.q x| * S :=
            mul_le_mul_of_nonneg_left a (abs_nonneg _)
          linarith
      _ = S * ∫ x in (0:ℝ)..1, |M'.q x - M.q x| := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (L1_le_L2 (hhc.intervalIntegrable _ _)
          ((hhc.pow 2).intervalIntegrable _ _)) hS0
  exact HA _ _ _ S K hX0 hY0 hS0 hXS hH hK hmain

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_global
