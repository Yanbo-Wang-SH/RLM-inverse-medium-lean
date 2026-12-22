import PaperVerify.RLMLsCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # thm:sharp — the high-frequency tail in the travel-time variable

`g` is continuous with `g(0) = g(S) = 0` and a derivative `g₁` continuous on `[0,S]`
(this is `g ∈ H¹₀(0,S)` in the form available for the media of the paper).  The data are
`D(k) = ∫₀^S g(τ) w(k,τ) dτ` with `|w(k,τ) - e^{2ikτ}| ≤ c/k` for `k ≥ 1`
(in the paper `w = e^{2ikr} m m̃` and `|m m̃ - 1| ≤ C/k` by lem:jost).  Then for `K ≥ 1`
`∫_K^∞ |D|² ≤ 2c²‖g‖₁²/K + π/(2K²) ‖g₁‖₂²`.
The first term is the `K^{-1/2}‖h‖₂` term, the second the `K^{-1}‖h‖_{H¹}` term of the proof. -/

open MeasureTheory Set Filter
open scoped Real
open Complex

namespace PaperVerify.IM2

open PaperVerify.ConcUnique (F)

lemma hasDerivAt_e2 (k σ : ℝ) :
    HasDerivAt (fun σ : ℝ => cexp (2 * I * k * σ)) (2 * I * k * cexp (2 * I * k * σ)) σ := by
  have h1 : HasDerivAt (fun y : ℂ => 2 * I * k * y) (2 * I * k) (σ : ℂ) :=
    ((hasDerivAt_id (σ : ℂ)).const_mul (2 * I * (k : ℂ))).congr_deriv (by ring)
  exact ((h1.cexp).comp_ofReal).congr_deriv (by ring)

/-- One integration by parts: `2ik ĝ(k) = -ĝ₁(k)`. -/
lemma F_ibp {S : ℝ} (hS : 0 < S) {g g1 : ℝ → ℝ} (hg : Continuous g)
    (hg1 : ContinuousOn g1 (Icc 0 S)) (hd : ∀ τ ∈ Ioo 0 S, HasDerivAt g (g1 τ) τ)
    (h0 : g 0 = 0) (hS0 : g S = 0) (k : ℝ) :
    2 * I * k * F S (fun τ => (g τ : ℂ)) k = -F S (fun τ => (g1 τ : ℂ)) k := by
  have hdd : ∀ τ ∈ Ioo 0 S, HasDerivAt (fun t : ℝ => cexp (2 * I * k * t) * (g t : ℂ))
      (2 * I * k * (cexp (2 * I * k * τ) * (g τ : ℂ)) + cexp (2 * I * k * τ) * (g1 τ : ℂ)) τ := by
    intro τ hτ
    exact ((hasDerivAt_e2 k τ).mul (hd τ hτ).ofReal_comp).congr_deriv (by ring)
  have he : Continuous fun t : ℝ => cexp (2 * I * k * t) := by fun_prop
  have hc1 : ContinuousOn (fun τ : ℝ => cexp (2 * I * k * τ) * (g1 τ : ℂ)) (Icc 0 S) :=
    he.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hg1)
  have hc2 : Continuous (fun τ : ℝ => cexp (2 * I * k * τ) * (g τ : ℂ)) :=
    he.mul (Complex.continuous_ofReal.comp hg)
  have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) hS.le
  have hi2 := hc2.intervalIntegrable (μ := volume) 0 S
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS.le hc2.continuousOn hdd
    ((hi2.const_mul _).add hi1)
  rw [intervalIntegral.integral_add (hi2.const_mul _) hi1,
    intervalIntegral.integral_const_mul] at hftc
  simp only [h0, hS0, Complex.ofReal_zero, mul_zero, sub_self] at hftc
  simp only [F]
  linear_combination hftc

/-- **thm:sharp, tail estimate** (travel-time variable). -/
theorem sharp_tail {S c : ℝ} (hS : 0 < S) {g g1 : ℝ → ℝ} {w : ℝ → ℝ → ℂ}
    (hg : Continuous g) (hg1 : ContinuousOn g1 (Icc 0 S))
    (hd : ∀ τ ∈ Ioo 0 S, HasDerivAt g (g1 τ) τ) (h0 : g 0 = 0) (hS0 : g S = 0)
    (hw : ∀ k : ℝ, 1 ≤ k → ∀ τ ∈ Ioc 0 S, ‖w k τ - cexp (2 * I * k * τ)‖ ≤ c / k)
    (hwi : ∀ k : ℝ, 1 ≤ k → IntegrableOn (fun τ => (g τ : ℂ) * w k τ) (Ioc 0 S))
    (hint : IntegrableOn (fun k : ℝ => ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ^ 2) (Ici 1))
    {K : ℝ} (hK : 1 ≤ K) :
    ∫ k in Ici K, ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ^ 2 ≤
      2 * c ^ 2 * (∫ τ in (0:ℝ)..S, |g τ|) ^ 2 / K +
        π / (2 * K ^ 2) * ∫ τ in (0:ℝ)..S, g1 τ ^ 2 := by
  have hK0 : 0 < K := by linarith
  set G1 := ∫ τ in (0:ℝ)..S, |g τ| with hG1def
  have hG10 : 0 ≤ G1 := intervalIntegral.integral_nonneg hS.le fun _ _ => abs_nonneg _
  -- Plancherel for `g₁`
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).exists_bound_of_continuousOn hg1
  have hg1cOn : ContinuousOn (fun τ => (g1 τ : ℂ)) (Icc 0 S) :=
    Complex.continuous_ofReal.comp_continuousOn hg1
  have hm : AEStronglyMeasurable (fun τ => (g1 τ : ℂ)) (volume.restrict (Ioc 0 S)) :=
    (hg1cOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmem' : MemLp (fun τ => (g1 τ : ℂ)) 2 (volume.restrict (Ioc 0 S)) :=
    MemLp.of_bound hm B ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => by
      rw [Complex.norm_real]; exact hB τ (Ioc_subset_Icc_self hτ))
  have hmem : MemLp ((Ioc 0 S).indicator (fun τ => (g1 τ : ℂ))) 2 :=
    (memLp_indicator_iff_restrict
      (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) S)).nullMeasurableSet).2 hmem'
  have hii : IntervalIntegrable (fun τ => (g1 τ : ℂ)) volume 0 S :=
    hg1cOn.intervalIntegrable_of_Icc hS.le
  have hFint : Integrable fun k : ℝ => ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2 :=
    PaperVerify.RLM.integrable_normF_sq hS.le hii hmem
  have hpl : ∫ k : ℝ, ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2 = π * ∫ τ in (0:ℝ)..S, g1 τ ^ 2 := by
    rw [ConcUnique.conc_plancherel hS.le hii hmem, intervalIntegral.integral_of_le hS.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- pointwise bound
  have hpt : ∀ k : ℝ, K ≤ k → ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ^ 2 ≤
      2 * c ^ 2 * G1 ^ 2 * k ^ (-2 : ℝ) +
        1 / (2 * K ^ 2) * ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2 := by
    intro k hk
    have hk0 : 0 < k := by linarith
    have hk1 : 1 ≤ k := hK.trans hk
    have hgi : IntegrableOn (fun τ : ℝ => (g τ : ℂ) * cexp (2 * I * k * τ)) (Ioc 0 S) :=
      ((Complex.continuous_ofReal.comp hg).mul (by fun_prop)).integrableOn_Ioc
    have hFg : F S (fun τ => (g τ : ℂ)) k = ∫ τ in Ioc 0 S, (g τ : ℂ) * cexp (2 * I * k * τ) := by
      rw [F, intervalIntegral.integral_of_le hS.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ => mul_comm _ _
    have hdiff : ‖(∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ) - F S (fun τ => (g τ : ℂ)) k‖ ≤
        c / k * G1 := by
      rw [hFg, ← integral_sub (hwi k hk1) hgi]
      calc ‖∫ τ in Ioc 0 S, ((g τ : ℂ) * w k τ - (g τ : ℂ) * cexp (2 * I * k * τ))‖
          ≤ ∫ τ in Ioc 0 S, c / k * |g τ| := by
            refine norm_integral_le_of_norm_le (continuous_const.mul hg.abs).integrableOn_Ioc ?_
            refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => ?_
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hw k hk1 τ hτ) (abs_nonneg _)
        _ = c / k * G1 := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le hS.le]
    have hib := F_ibp hS hg hg1 hd h0 hS0 k
    have hn : 2 * k * ‖F S (fun τ => (g τ : ℂ)) k‖ = ‖F S (fun τ => (g1 τ : ℂ)) k‖ := by
      have h := congrArg norm hib
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hk0, Complex.norm_ofNat, mul_one] at h
      exact h
    have hb : ‖F S (fun τ => (g τ : ℂ)) k‖ ≤ ‖F S (fun τ => (g1 τ : ℂ)) k‖ / (2 * K) := by
      rw [le_div_iff₀ (by positivity), ← hn]
      nlinarith [norm_nonneg (F S (fun τ => (g τ : ℂ)) k)]
    have ha : ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ≤
        c / k * G1 + ‖F S (fun τ => (g1 τ : ℂ)) k‖ / (2 * K) := by
      have h := norm_add_le ((∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ) - F S (fun τ => (g τ : ℂ)) k)
        (F S (fun τ => (g τ : ℂ)) k)
      rw [sub_add_cancel] at h
      linarith
    calc ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ^ 2
        ≤ (c / k * G1 + ‖F S (fun τ => (g1 τ : ℂ)) k‖ / (2 * K)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ha 2
      _ ≤ 2 * (c / k * G1) ^ 2 + 2 * (‖F S (fun τ => (g1 τ : ℂ)) k‖ / (2 * K)) ^ 2 := by
          nlinarith [sq_nonneg (c / k * G1 - ‖F S (fun τ => (g1 τ : ℂ)) k‖ / (2 * K))]
      _ = _ := by
          rw [Real.rpow_neg hk0.le, Real.rpow_two]; ring
  have hb1 : IntegrableOn (fun k : ℝ => 2 * c ^ 2 * G1 ^ 2 * k ^ (-2 : ℝ)) (Ioi K) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hK0).const_mul _
  have hb2 : IntegrableOn
      (fun k : ℝ => 1 / (2 * K ^ 2) * ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2) (Ioi K) :=
    (hFint.const_mul _).integrableOn
  have hintK : IntegrableOn (fun k : ℝ => ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ^ 2) (Ioi K) :=
    hint.mono_set fun k hk => hK.trans (le_of_lt hk)
  have e1 : ∫ k in Ioi K, k ^ (-2 : ℝ) = K⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hK0]
    norm_num [Real.rpow_neg_one]
  have e2 : ∫ k in Ioi K, ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2 ≤ π * ∫ τ in (0:ℝ)..S, g1 τ ^ 2 := by
    rw [← hpl]
    exact setIntegral_le_integral hFint (Eventually.of_forall fun k => by positivity)
  rw [integral_Ici_eq_integral_Ioi]
  calc ∫ k in Ioi K, ‖∫ τ in Ioc 0 S, (g τ : ℂ) * w k τ‖ ^ 2
      ≤ ∫ k in Ioi K, (2 * c ^ 2 * G1 ^ 2 * k ^ (-2 : ℝ) +
          1 / (2 * K ^ 2) * ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2) :=
        setIntegral_mono_on hintK (hb1.add hb2) measurableSet_Ioi fun k hk => hpt k hk.le
    _ = 2 * c ^ 2 * G1 ^ 2 * (∫ k in Ioi K, k ^ (-2 : ℝ)) +
          1 / (2 * K ^ 2) * ∫ k in Ioi K, ‖F S (fun τ => (g1 τ : ℂ)) k‖ ^ 2 := by
        rw [integral_add hb1 hb2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * c ^ 2 * G1 ^ 2 * K⁻¹ + 1 / (2 * K ^ 2) * (π * ∫ τ in (0:ℝ)..S, g1 τ ^ 2) := by
        rw [e1]; gcongr
    _ = _ := by ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.sharp_tail
