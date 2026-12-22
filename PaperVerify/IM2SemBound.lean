import PaperVerify.RLMHs

/-! # A bound for the Slobodeckij seminorm of a bounded Lipschitz function

If `|g(x) - g(y)| ≤ S` and `|g(x) - g(y)| ≤ L|x - y|` on `(0,1]`, then for `0 < σ < 1`, `ρ > 0`,
`[g]²_σ ≤ 2 (L² ρ^{2-2σ}/(2-2σ) + S² ρ^{-2σ}/(2σ))`. -/

open MeasureTheory Set
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.InterpFrac (Sem)

/-- the dominating kernel, supported on `t > 0` -/
noncomputable def Pk (σ L S ρ : ℝ) : ℝ → ℝ≥0∞ := fun t =>
  (Ioc 0 ρ).indicator (fun t => ENNReal.ofReal (L ^ 2 * t ^ (1 - 2 * σ))) t +
    (Ioi ρ).indicator (fun t => ENNReal.ofReal (S ^ 2 * t ^ (-(1 + 2 * σ)))) t

lemma meas_P1 (σ L : ℝ) : Measurable fun t : ℝ => ENNReal.ofReal (L ^ 2 * t ^ (1 - 2 * σ)) :=
  (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal

lemma meas_P2 (σ S : ℝ) : Measurable fun t : ℝ => ENNReal.ofReal (S ^ 2 * t ^ (-(1 + 2 * σ))) :=
  (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal

lemma measurable_Pk (σ L S ρ : ℝ) : Measurable (Pk σ L S ρ) := by
  unfold Pk
  exact ((meas_P1 σ L).indicator measurableSet_Ioc).add ((meas_P2 σ S).indicator measurableSet_Ioi)

lemma lint_Pk {σ L S ρ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hρ : 0 < ρ) :
    ∫⁻ t, Pk σ L S ρ t = ENNReal.ofReal (L ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ))) +
      ENNReal.ofReal (S ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ))) := by
  unfold Pk
  rw [lintegral_add_left ((meas_P1 σ L).indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioi]
  congr 1
  · have I1 : Integrable (fun t : ℝ => L ^ 2 * t ^ (1 - 2 * σ)) (volume.restrict (Ioc 0 ρ)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    have nn1 : 0 ≤ᵐ[volume.restrict (Ioc 0 ρ)] fun t : ℝ => L ^ 2 * t ^ (1 - 2 * σ) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal I1 nn1]
    congr 1
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hρ.le,
      integral_rpow (Or.inl (by linarith)), show 1 - 2 * σ + 1 = 2 - 2 * σ by ring,
      Real.zero_rpow (by linarith), sub_zero]
  · have I2 : Integrable (fun t : ℝ => S ^ 2 * t ^ (-(1 + 2 * σ))) (volume.restrict (Ioi ρ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hρ).const_mul _
    have nn2 : 0 ≤ᵐ[volume.restrict (Ioi ρ)] fun t : ℝ => S ^ 2 * t ^ (-(1 + 2 * σ)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hρ.trans ht).le _)
    rw [← ofReal_integral_eq_lintegral_ofReal I2 nn2]
    congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hρ,
      show -(1 + 2 * σ) + 1 = -(2 * σ) by ring, neg_div_neg_eq]

lemma kernel_aux {σ L S ρ t d : ℝ} (ht : 0 < t) (hd1 : d ^ 2 ≤ S ^ 2)
    (hd2 : d ^ 2 ≤ L ^ 2 * t ^ 2) :
    ENNReal.ofReal (d ^ 2 / t ^ (1 + 2 * σ)) ≤ Pk σ L S ρ t := by
  have hp : 0 < t ^ (1 + 2 * σ) := Real.rpow_pos_of_pos ht _
  show _ ≤ (Ioc 0 ρ).indicator (fun t => ENNReal.ofReal (L ^ 2 * t ^ (1 - 2 * σ))) t +
    (Ioi ρ).indicator (fun t => ENNReal.ofReal (S ^ 2 * t ^ (-(1 + 2 * σ)))) t
  by_cases h : t ≤ ρ
  · rw [indicator_of_mem (show t ∈ Ioc 0 ρ from ⟨ht, h⟩)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
    have e : t ^ (1 - 2 * σ) = t ^ 2 / t ^ (1 + 2 * σ) := by
      rw [show (1:ℝ) - 2 * σ = 2 - (1 + 2 * σ) by ring, Real.rpow_sub ht, Real.rpow_two]
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right hd2 hp.le
  · rw [indicator_of_mem (show t ∈ Ioi ρ from not_le.1 h)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hd1 hp.le

lemma kernel_le {g : ℝ → ℝ} {σ L S ρ x y : ℝ} (hS : |g x - g y| ≤ S)
    (hL : |g x - g y| ≤ L * |x - y|) :
    ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) ≤
      Pk σ L S ρ (x - y) + Pk σ L S ρ (y - x) := by
  have hd1 : (g x - g y) ^ 2 ≤ S ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hS 2
    rwa [sq_abs] at this
  have hd2 : (g x - g y) ^ 2 ≤ L ^ 2 * |x - y| ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hL 2
    rwa [sq_abs, mul_pow] at this
  rcases lt_trichotomy x y with h | h | h
  · have ht : 0 < y - x := by linarith
    have e : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos ht]
    rw [e] at hd2 ⊢
    exact le_trans (kernel_aux ht hd1 hd2) le_add_self
  · rw [h]; simp
  · have ht : 0 < x - y := by linarith
    rw [abs_of_pos ht] at hd2 ⊢
    exact le_trans (kernel_aux ht hd1 hd2) le_self_add

theorem Sem_le_lip {g : ℝ → ℝ} {σ L S ρ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hρ : 0 < ρ)
    (hS : ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1, |g x - g y| ≤ S)
    (hL : ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1, |g x - g y| ≤ L * |x - y|) :
    Sem σ g 0 1 ≤ 2 * (ENNReal.ofReal (L ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ))) +
      ENNReal.ofReal (S ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ)))) := by
  have mP := measurable_Pk σ L S ρ
  unfold Sem
  calc ∫⁻ x in Ioc (0:ℝ) 1, ∫⁻ y in Ioc (0:ℝ) 1,
        ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))
      ≤ ∫⁻ _ in Ioc (0:ℝ) 1, 2 * (ENNReal.ofReal (L ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ))) +
          ENNReal.ofReal (S ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ)))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
        calc ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))
            ≤ ∫⁻ y in Ioc (0:ℝ) 1, (Pk σ L S ρ (x - y) + Pk σ L S ρ (y - x)) :=
              setLIntegral_mono' measurableSet_Ioc fun y hy => kernel_le (hS x hx y hy) (hL x hx y hy)
          _ ≤ ∫⁻ y, (Pk σ L S ρ (x - y) + Pk σ L S ρ (y - x)) := setLIntegral_le_lintegral _ _
          _ = (∫⁻ y, Pk σ L S ρ (x - y)) + ∫⁻ y, Pk σ L S ρ (y - x) :=
              lintegral_add_left (mP.comp (measurable_const.sub measurable_id)) _
          _ = _ := by
              rw [lintegral_sub_left_eq_self (Pk σ L S ρ) x,
                lintegral_sub_right_eq_self (Pk σ L S ρ) x, lint_Pk hσ0 hσ1 hρ]
              exact (two_mul _).symm
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

theorem Sem_lip_fin {g : ℝ → ℝ} {σ L S ρ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hρ : 0 < ρ)
    (hS : ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1, |g x - g y| ≤ S)
    (hL : ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1, |g x - g y| ≤ L * |x - y|) :
    Sem σ g 0 1 ≠ ⊤ ∧ (Sem σ g 0 1).toReal ≤
      2 * (L ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ)) + S ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ))) := by
  have h := Sem_le_lip hσ0 hσ1 hρ hS hL
  have ha1 : 0 ≤ L ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (Real.rpow_nonneg hρ.le _) (by linarith))
  have ha2 : 0 ≤ S ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (Real.rpow_nonneg hρ.le _) (by linarith))
  have hfin : 2 * (ENNReal.ofReal (L ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ))) +
      ENNReal.ofReal (S ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  refine ⟨ne_top_of_le_ne_top hfin h, ?_⟩
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha1, ENNReal.toReal_ofReal ha2, ENNReal.toReal_ofNat] at this

end PaperVerify.IM2

#print axioms PaperVerify.IM2.Sem_lip_fin
