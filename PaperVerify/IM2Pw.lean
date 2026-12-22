import PaperVerify.IM2Pw1
import PaperVerify.RLMTail

/-! # prop:pw — the pointwise bound `|R(k)| ≤ C ‖h‖_{C¹} ‖h‖_{C²}`

For `q, q̃ = q + h` in the class `InZ μ Q` and every real `k ≠ 0`.  `S₁ ≥ ‖h‖_{C¹[0,1]}`,
`S₂ ≥ ‖h‖_{C²[0,1]}` (`h'' = q̃'' - q''` on `(0,1)`).
For `|k| ≥ 1`: (eq:Ribp) `R = -u(0)²/(2p(0)) - ½∫(u²/p)' 𝓔` (`RLM.Ribp`), `‖u‖_∞ ≤ C‖h‖_{C¹}`
(`u_norm_le`), `‖u'‖_∞ ≤ C‖h‖_{C²}` (`du_norm_le`).  For `0 < |k| < 1`: `Rem_le_cubic`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM

section

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

lemma N1_le {S : ℝ} (hS : ∀ t ∈ Icc (0:ℝ) 1, |hd M M' t| ≤ S ∧ |hd1 M M' t| ≤ S) :
    N1 M M' ≤ 2 * S := by
  have h := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_N1 M M' 0 1)
    (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := 2 * S)) fun t ht => by
      have := hS t ht; linarith
  simpa [N1] using h

/-- `|R(k)| ≤ C_hi S₁ S₂` for `|k| ≥ 1` -/
lemma pw_high {k : ℝ} (hk : 1 ≤ |k|) {S1 S2 : ℝ}
    (hS1 : ∀ t ∈ Icc (0:ℝ) 1, |hd M M' t| ≤ S1 ∧ |hd1 M M' t| ≤ S1)
    (hS2 : ∀ t ∈ Icc (0:ℝ) 1, |hd M M' t| ≤ S2 ∧ |hd1 M M' t| ≤ S2 ∧ |hd2 M M' t| ≤ S2) :
    ‖Rem M M' k‖ ≤ ((2 * Cu μ Q) ^ 2 / (2 * (μ / Med.Ebar μ Q)) +
      1 / 2 * (2 * (2 * Cu μ Q) * CdU μ Q / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q) ^ 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) / (μ / Med.Ebar μ Q) ^ 2) *
        (Med.Ebar μ Q ^ 2 / μ)) * S1 * S2 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hπ : 0 < μ / Med.Ebar μ Q := by positivity
  have hCu := Cu_nonneg hZ hZ'
  have h11 : hd1 M M' 1 = 0 := by simp [hd1, M.q1_one, M'.q1_one]
  -- notation
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℂ, u = udiff M.q M'.q k := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = imp M.q k := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ → ℂ, u' = fun x => I * k * (hd M M' x : ℂ) -
      I * k * (udiff M.q M'.q k x + 2 * imp M.q k x) * udiff M.q M'.q k x := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ → ℂ, p' = dimp M k := ⟨_, rfl⟩
  have hud : ∀ x, HasDerivAt u (u' x) x := fun x => by
    rw [hu, hu']
    have := hasDerivAt_udiff hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk0 x
    simpa [hd] using this
  have hpd : ∀ x, HasDerivAt p (p' x) x := fun x => by
    rw [hp, hp']; exact hasDerivAt_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk0 x
  have hpge : ∀ x ∈ Icc (0:ℝ) 1, μ / Med.Ebar μ Q ≤ ‖p x‖ := fun x hx => by
    rw [hp]; exact (M.imp_re_ge hZ hk0 hx).trans (Complex.re_le_norm _)
  have hpne : ∀ x ∈ Icc (0:ℝ) 1, p x ≠ 0 := fun x hx h => by
    have := hpge x hx; rw [h, norm_zero] at this; linarith
  have hu2 : ∀ x, HasDerivAt (fun x => u x ^ 2) (2 * u x * u' x) x := fun x =>
    ((hud x).pow 2).congr_deriv (by norm_num)
  have hq : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => u x ^ 2 / p x)
      (2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) x := fun x hx => by
    have hne := hpne x hx
    refine ((hu2 x).div (hpd x) hne).congr_deriv ?_
    field_simp
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hud x).continuousAt
  have cp : Continuous p := continuous_iff_continuousAt.2 fun x => (hpd x).continuousAt
  have cp' : Continuous p' := by rw [hp']; exact continuous_dimp M hk0
  have cu' : Continuous u' := by
    rw [hu']
    have c1 : Continuous (udiff M.q M'.q k) := by rw [← hu]; exact cu
    have c2 : Continuous (imp M.q k) := by rw [← hp]; exact cp
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_hd M M'))).sub
      ((continuous_const.mul (c1.add (continuous_const.mul c2))).mul c1)
  have hqc : ContinuousOn (fun x => 2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) (Icc 0 1) :=
    (((continuous_const.mul cu).mul cu').continuousOn.div cp.continuousOn hpne).sub
      (((cu.pow 2).mul cp').continuousOn.div (cp.pow 2).continuousOn
        fun x hx => pow_ne_zero 2 (hpne x hx))
  have hu1 : u 1 = 0 := by
    rw [hu]
    simp [udiff, imp_one M.hμ0 M.hd M.hc1 M.h0 M.hμ hk0,
      imp_one M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk0]
  have hR := Ribp (κ := I * k) (p := p) (E := Ef M.q k) (u := u) hpne cp.continuousOn
    (fun x _ => by rw [hp]; exact hasDerivAt_Ef M.hμ0 M.hd M.hc1 M.h0 M.hμ hk0 x)
    (Ef_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk0) hq hqc hu1
  have hre := rexact hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk0
  have hRem : Rem M M' k = -(u 0 ^ 2 / (2 * p 0)) - 1 / 2 * ∫ x in (0:ℝ)..1,
      (2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) * Ef M.q k x := by
    rw [← hR, hu]
    unfold Rem
    rw [show DF M.q (hd M M') k = DF M.q (fun t => M'.q t - M.q t) k from rfl, hre]
  -- bounds
  have hS10 : 0 ≤ S1 := (abs_nonneg _).trans (hS1 0 ⟨le_rfl, zero_le_one⟩).1
  have hS20 : 0 ≤ S2 := (abs_nonneg _).trans (hS2 0 ⟨le_rfl, zero_le_one⟩).1
  have hN1 := N1_le hZ hZ' hS1
  have hN2 := N1_le hZ hZ' (fun t ht => ⟨(hS2 t ht).1, (hS2 t ht).2.1⟩)
  have hua : ∀ x ∈ Icc (0:ℝ) 1, ‖u x‖ ≤ 2 * Cu μ Q * S1 := fun x hx => by
    rw [hu]; exact (u_norm_le hZ hZ' hk hx).trans (by nlinarith)
  have hub : ∀ x ∈ Icc (0:ℝ) 1, ‖u x‖ ≤ 2 * Cu μ Q * S2 := fun x hx => by
    rw [hu]; exact (u_norm_le hZ hZ' hk hx).trans (by nlinarith)
  have hdu : ∀ x ∈ Icc (0:ℝ) 1, ‖u' x‖ ≤ CdU μ Q * S2 := fun x hx => by
    rw [hu']; exact du_norm_le hZ hZ' hk hx h11 hS2
  have hdp : ∀ x ∈ Icc (0:ℝ) 1, ‖p' x‖ ≤ Q / (2 * Real.sqrt μ) + Med.H1bar μ Q := fun x hx => by
    rw [hp']; exact imp_deriv_le hZ hk hx
  have ha0 : 0 ≤ 2 * Cu μ Q * S1 := by positivity
  have hb0 : 0 ≤ 2 * Cu μ Q * S2 := by positivity
  have hq1 : ∀ x ∈ Icc (0:ℝ) 1, ‖2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2‖ ≤
      2 * (2 * Cu μ Q * S1) * (CdU μ Q * S2) / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) /
          (μ / Med.Ebar μ Q) ^ 2 := by
    intro x hx
    have h1 := hua x hx
    have h2 := hub x hx
    have h3 := hdu x hx
    have h4 := hdp x hx
    have h5 := hpge x hx
    have n1 : ‖2 * u x * u' x‖ ≤ 2 * (2 * Cu μ Q * S1) * (CdU μ Q * S2) := by
      rw [norm_mul, norm_mul]
      have h2' : ‖(2:ℂ)‖ = 2 := by simp
      rw [h2']
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h3 (norm_nonneg _)
        (by positivity)
    have n2 : ‖u x ^ 2 * p' x‖ ≤ (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) *
        (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) := by
      rw [norm_mul, norm_pow, sq]
      exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) ha0) h4 (norm_nonneg _)
        (mul_nonneg ha0 hb0)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      exact div_le_div₀ ((norm_nonneg _).trans n1) n1 hπ h5
    · rw [norm_div, norm_pow]
      exact div_le_div₀ ((norm_nonneg _).trans n2) n2 (pow_pos hπ 2)
        (pow_le_pow_left₀ hπ.le h5 2)
  have hint : ‖∫ x in (0:ℝ)..1, (2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) *
      Ef M.q k x‖ ≤ (2 * (2 * Cu μ Q * S1) * (CdU μ Q * S2) / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) /
          (μ / Med.Ebar μ Q) ^ 2) * (Med.Ebar μ Q ^ 2 / μ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun x => (2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) * Ef M.q k x)
      (C := (2 * (2 * Cu μ Q * S1) * (CdU μ Q * S2) / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) /
          (μ / Med.Ebar μ Q) ^ 2) * (Med.Ebar μ Q ^ 2 / μ)) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
        rw [norm_mul]
        exact mul_le_mul (hq1 x hx') (Ef_le hZ hk0 hx') (norm_nonneg _)
          ((norm_nonneg _).trans (hq1 x hx')))
    simpa using h
  have h0 : ‖u 0 ^ 2 / (2 * p 0)‖ ≤
      (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) / (2 * (μ / Med.Ebar μ Q)) := by
    have hx0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [norm_div, norm_pow, sq, norm_mul]
    have h2' : ‖(2:ℂ)‖ = 2 := by simp
    rw [h2']
    exact div_le_div₀ (mul_nonneg ha0 hb0)
      (mul_le_mul (hua 0 hx0) (hub 0 hx0) (norm_nonneg _) ha0) (by positivity)
      (mul_le_mul_of_nonneg_left (hpge 0 hx0) (by norm_num))
  rw [hRem]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  calc ‖-(u 0 ^ 2 / (2 * p 0)) - 1 / 2 * ∫ x in (0:ℝ)..1,
        (2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) * Ef M.q k x‖
      ≤ ‖u 0 ^ 2 / (2 * p 0)‖ + 1 / 2 * ‖∫ x in (0:ℝ)..1,
          (2 * u x * u' x / p x - u x ^ 2 * p' x / p x ^ 2) * Ef M.q k x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul, h12]
    _ ≤ (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) / (2 * (μ / Med.Ebar μ Q)) +
          1 / 2 * ((2 * (2 * Cu μ Q * S1) * (CdU μ Q * S2) / (μ / Med.Ebar μ Q) +
            (2 * Cu μ Q * S1) * (2 * Cu μ Q * S2) * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) /
              (μ / Med.Ebar μ Q) ^ 2) * (Med.Ebar μ Q ^ 2 / μ)) :=
        add_le_add h0 (mul_le_mul_of_nonneg_left hint (by norm_num))
    _ = _ := by ring

/-- `|R(k)| ≤ (E²/μ)³ S₁ S₂` for `0 < |k| ≤ 1` -/
lemma pw_low {k : ℝ} (hk : k ≠ 0) (hk1 : |k| ≤ 1) {S1 S2 : ℝ}
    (hS1 : ∀ t ∈ Icc (0:ℝ) 1, |hd M M' t| ≤ S1) (hS2 : ∀ t ∈ Icc (0:ℝ) 1, |hd M M' t| ≤ S2) :
    ‖Rem M M' k‖ ≤ (Med.Ebar μ Q ^ 2 / μ) ^ 3 * S1 * S2 := by
  have hμ := hZ.hμ
  have h := Rem_le_cubic hZ hZ' hk
  have hc := (continuous_hd M M').abs
  have i1 : ∫ t in (0:ℝ)..1, |hd M M' t| ≤ S1 := by
    have := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := S1)) hS1
    simpa using this
  have i2 : ∫ t in (0:ℝ)..1, |hd M M' t| ≤ S2 := by
    have := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := S2)) hS2
    simpa using this
  have i0 : 0 ≤ ∫ t in (0:ℝ)..1, |hd M M' t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have hk3 : |k| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hk1
  have hC : 0 ≤ (Med.Ebar μ Q ^ 2 / μ) ^ 3 := by positivity
  have hsq : (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2 ≤ S1 * S2 := by
    rw [sq]; exact mul_le_mul i1 i2 i0 (i0.trans i1)
  calc ‖Rem M M' k‖ ≤ |k| ^ 3 * (Med.Ebar μ Q ^ 2 / μ) ^ 3 *
        (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2 := h
    _ ≤ 1 * (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (S1 * S2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk3 hC) hsq (sq_nonneg _) (by positivity)
    _ = _ := by ring

end

/-- **prop:pw**: `|R(k)| ≤ C ‖h‖_{C¹} ‖h‖_{C²}` for all real `k ≠ 0`, uniformly on the class. -/
theorem prop_pw {μ Q : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M M' : Med, M.InZ μ Q → M'.InZ μ Q → ∀ S1 S2 : ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, |M'.q t - M.q t| ≤ S1 ∧ |M'.q1 t - M.q1 t| ≤ S1) →
      (∀ t ∈ Icc (0:ℝ) 1, |M'.q t - M.q t| ≤ S2 ∧ |M'.q1 t - M.q1 t| ≤ S2 ∧
        |M'.q2 t - M.q2 t| ≤ S2) →
      ∀ k : ℝ, k ≠ 0 →
      ‖Fdat M'.q k - Fdat M.q k - DF M.q (fun t => M'.q t - M.q t) k‖ ≤ C * S1 * S2 := by
  refine ⟨max 0 ((2 * Cu μ Q) ^ 2 / (2 * (μ / Med.Ebar μ Q)) +
      1 / 2 * (2 * (2 * Cu μ Q) * CdU μ Q / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q) ^ 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) / (μ / Med.Ebar μ Q) ^ 2) *
        (Med.Ebar μ Q ^ 2 / μ)) + (Med.Ebar μ Q ^ 2 / μ) ^ 3,
    add_nonneg (le_max_left _ _) (by positivity), ?_⟩
  intro M M' hZ hZ' S1 S2 hS1 hS2 k hk
  have hS10 : 0 ≤ S1 := (abs_nonneg _).trans (hS1 0 ⟨le_rfl, zero_le_one⟩).1
  have hS20 : 0 ≤ S2 := (abs_nonneg _).trans (hS2 0 ⟨le_rfl, zero_le_one⟩).1
  have hSS : 0 ≤ S1 * S2 := mul_nonneg hS10 hS20
  have hlo : 0 ≤ (Med.Ebar μ Q ^ 2 / μ) ^ 3 := by positivity
  show ‖Rem M M' k‖ ≤ _
  by_cases h1 : 1 ≤ |k|
  · have h := pw_high hZ hZ' h1 hS1 hS2
    have hm := le_max_right 0 ((2 * Cu μ Q) ^ 2 / (2 * (μ / Med.Ebar μ Q)) +
      1 / 2 * (2 * (2 * Cu μ Q) * CdU μ Q / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q) ^ 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) / (μ / Med.Ebar μ Q) ^ 2) *
        (Med.Ebar μ Q ^ 2 / μ))
    nlinarith [mul_le_mul_of_nonneg_right hm hSS, mul_nonneg hlo hSS]
  · have h := pw_low hZ hZ' hk (not_le.1 h1).le (fun t ht => (hS1 t ht).1)
      (fun t ht => (hS2 t ht).1)
    have hm := le_max_left 0 ((2 * Cu μ Q) ^ 2 / (2 * (μ / Med.Ebar μ Q)) +
      1 / 2 * (2 * (2 * Cu μ Q) * CdU μ Q / (μ / Med.Ebar μ Q) +
        (2 * Cu μ Q) ^ 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) / (μ / Med.Ebar μ Q) ^ 2) *
        (Med.Ebar μ Q ^ 2 / μ))
    nlinarith [mul_nonneg hm hSS]

end PaperVerify.IM2

#print axioms PaperVerify.IM2.prop_pw
