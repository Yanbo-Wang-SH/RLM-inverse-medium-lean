import PaperVerify.IM2Lower1

/-! # thm:remlower — the quadratic part of the remainder at `q = 0`

For a medium `h` and the zero medium, with `u = p_h - 1`, `W(t) = ∫_t^1 h e^{2iks} ds`:
`e^{2ikt} u = ik V - ik W`, `V(t) = ∫_t^1 u² e^{2iks} ds` (variation of constants for the
Riccati equation), `R = ik ∫ u² e^{2ikt}` (lem:Rexact), and
`R₂ = -(k²/2) (W(0)² - 2 ∫₀¹ W h)`.  Then `|R - R₂| ≤ k³ (U⁴ + 2 H U²)` when `|u| ≤ U`,
`|h| ≤ H` on `[0,1]`. -/

open MeasureTheory Set Filter Topology
open Complex (I)

namespace PaperVerify.IM2

open PaperVerify.RLM

local notation "cexp" => Complex.exp

lemma hasDerivAt_cexp_lin (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (c * x)) (c * cexp (c * x)) x := by
  have h1 : HasDerivAt (fun y : ℂ => c * y) c (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).const_mul c).congr_deriv (by ring)
  exact ((h1.cexp).comp_ofReal).congr_deriv (by ring)

lemma cont_cexp_lin (c : ℂ) : Continuous fun x : ℝ => cexp (c * x) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma norm_cexp_2ik (k x : ℝ) : ‖cexp (2 * I * k * x)‖ = 1 := by
  rw [show 2 * I * (k : ℂ) * (x : ℂ) = ((2 * k * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma norm_cexp_m2ik (k x : ℝ) : ‖cexp (-(2 * I * k) * x)‖ = 1 := by
  rw [show -(2 * I * (k : ℂ)) * (x : ℂ) = ((-(2 * k * x) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma imp_q0 {k : ℝ} (hk : k ≠ 0) (x : ℝ) : imp (fun _ => 0) k x = 1 := by
  have hj : jost (fun _ => 0) k = fun x : ℝ => cexp (I * k * x) := funext (jost_q0 k)
  have h1 := hasDerivAt_jost (q := fun _ => (0:ℝ)) (k := k) continuous_const (fun _ _ => rfl) x
  rw [hj] at h1
  have h2 : HasDerivAt (fun x : ℝ => cexp (I * k * x)) (I * k * cexp (I * k * x)) x :=
    hasDerivAt_cexp_lin (I * k) x
  have e := h1.unique h2
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [imp, e, jost_q0]
  exact div_self (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hk') (Complex.exp_ne_zero _))

/-- `W(t) = ∫_t^1 h e^{2iks} ds` -/
noncomputable def Wf (h : ℝ → ℝ) (k t : ℝ) : ℂ := ∫ s in t..1, (h s : ℂ) * cexp (2 * I * k * s)

lemma hasDerivAt_Wf {h : ℝ → ℝ} (hh : Continuous h) (k t : ℝ) :
    HasDerivAt (Wf h k) (-((h t : ℂ) * cexp (2 * I * k * t))) t :=
  hasDerivAt_back ((Complex.continuous_ofReal.comp hh).mul (cont_cexp_lin (2 * I * k))) t

lemma Wf_one (h : ℝ → ℝ) (k : ℝ) : Wf h k 1 = 0 := by
  unfold Wf; exact intervalIntegral.integral_same

/-- `2ik ∫₀¹ e^{-2ikt} W² = W(0)² - 2 ∫₀¹ W h` -/
lemma W_ibp {h : ℝ → ℝ} (hh : Continuous h) (k : ℝ) :
    2 * I * k * ∫ t in (0:ℝ)..1, cexp (-(2 * I * k) * t) * (Wf h k t * Wf h k t) =
      Wf h k 0 * Wf h k 0 - 2 * ∫ t in (0:ℝ)..1, Wf h k t * (h t : ℂ) := by
  have hW := hasDerivAt_Wf hh k
  have Wc : Continuous (Wf h k) := continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  have hc : Continuous fun t : ℝ => (h t : ℂ) := Complex.continuous_ofReal.comp hh
  have ce := cont_cexp_lin (-(2 * I * k))
  have hbe : ∀ t : ℝ, cexp (2 * I * k * t) * cexp (-(2 * I * k) * t) = 1 := fun t => by
    rw [← Complex.exp_add, show 2 * I * (k : ℂ) * (t : ℂ) + -(2 * I * k) * t = 0 by ring,
      Complex.exp_zero]
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Wf h k t * Wf h k t * cexp (-(2 * I * k) * t))
      (-(2 * (Wf h k t * (h t : ℂ))) -
        2 * I * k * (cexp (-(2 * I * k) * t) * (Wf h k t * Wf h k t))) t := fun t => by
    have hWW : HasDerivAt (fun t : ℝ => Wf h k t * Wf h k t)
        (-((h t : ℂ) * cexp (2 * I * k * t)) * Wf h k t +
          Wf h k t * -((h t : ℂ) * cexp (2 * I * k * t))) t := (hW t).mul (hW t)
    refine (hWW.mul (hasDerivAt_cexp_lin (-(2 * I * k)) t)).congr_deriv ?_
    linear_combination (-(2 * (Wf h k t * (h t : ℂ)))) * hbe t
  have i1 : IntervalIntegrable (fun t : ℝ => -(2 * (Wf h k t * (h t : ℂ)))) volume 0 1 :=
    ((continuous_const.mul (Wc.mul hc)).neg).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ =>
      2 * I * k * (cexp (-(2 * I * k) * t) * (Wf h k t * Wf h k t))) volume 0 1 :=
    (continuous_const.mul (ce.mul (Wc.mul Wc))).intervalIntegrable _ _
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hG t) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at ftc
  simp only [Wf_one, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    zero_sub] at ftc
  linear_combination -ftc

section approx

variable {N M : Med} {μ Q : ℝ} (hZ : N.InZ μ Q) (hZ' : M.InZ μ Q)
include hZ hZ'

/-- `|u| ≤ |k| (E²/μ) ‖h‖_{L¹}` -/
lemma udiff_le_L1 {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖udiff N.q M.q k x‖ ≤ |k| * (Med.Ebar μ Q ^ 2 / μ) * ∫ t in (0:ℝ)..1, |M.q t - N.q t| := by
  have := norm_udiff_le hZ.hμ N.hd N.hc1 N.h0 hZ.lb hZ.B_le M.hd M.hc1 M.h0 hZ'.lb hZ'.B_le hk hx
  exact this

theorem rem_approx (hN : ∀ x, N.q x = 0) {k U H : ℝ} (hk : 0 < k)
    (hU : ∀ x ∈ Icc (0:ℝ) 1, ‖udiff N.q M.q k x‖ ≤ U)
    (hH : ∀ x ∈ Icc (0:ℝ) 1, |M.q x| ≤ H) :
    ‖Rem N M k - (-((k : ℂ) ^ 2 / 2) * (Wf M.q k 0 * Wf M.q k 0 -
      2 * ∫ t in (0:ℝ)..1, Wf M.q k t * (M.q t : ℂ)))‖ ≤ k ^ 3 * (U ^ 4 + 2 * H * U ^ 2) := by
  have hk0 : k ≠ 0 := hk.ne'
  have eN : N.q = fun _ => 0 := funext hN
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (left_mem_Icc.2 zero_le_one))
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℂ, u = udiff N.q M.q k := ⟨_, rfl⟩
  rw [← hu] at hU
  have hc : Continuous fun t : ℝ => (M.q t : ℂ) := Complex.continuous_ofReal.comp M.qc
  have ce := cont_cexp_lin (2 * I * k)
  have ceb := cont_cexp_lin (-(2 * I * k))
  have hbe : ∀ t : ℝ, cexp (-(2 * I * k) * t) * cexp (2 * I * k * t) = 1 := fun t => by
    rw [← Complex.exp_add, show -(2 * I * (k : ℂ)) * (t : ℂ) + 2 * I * k * t = 0 by ring,
      Complex.exp_zero]
  have hud : ∀ x, HasDerivAt u (I * k * (M.q x : ℂ) - I * k * (u x + 2) * u x) x := fun x => by
    have h := hasDerivAt_udiff hZ.hμ N.hd N.hc1 N.h0 hZ.lb M.hd M.hc1 M.h0 hZ'.lb hk0 x
    rw [← hu] at h
    refine h.congr_deriv ?_
    rw [hN x, eN, imp_q0 hk0]
    push_cast; ring
  have uc : Continuous u := continuous_iff_continuousAt.2 fun x => (hud x).continuousAt
  have u1 : u 1 = 0 := by
    rw [hu, udiff_def, imp_one hZ'.hμ M.hd M.hc1 M.h0 hZ'.lb hk0,
      imp_one hZ.hμ N.hd N.hc1 N.h0 hZ.lb hk0, sub_self]
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℂ, V = fun t => ∫ s in t..1, u s ^ 2 * cexp (2 * I * k * s) :=
    ⟨_, rfl⟩
  have cV0 : Continuous fun s : ℝ => u s ^ 2 * cexp (2 * I * k * s) := (uc.pow 2).mul ce
  have hVd : ∀ t, HasDerivAt V (-(u t ^ 2 * cexp (2 * I * k * t))) t := fun t => by
    rw [hV]; exact hasDerivAt_back cV0 t
  have Vc : Continuous V := continuous_iff_continuousAt.2 fun x => (hVd x).continuousAt
  have hW := hasDerivAt_Wf M.qc k
  have Wc : Continuous (Wf M.q k) := continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  -- variation of constants
  have voc : ∀ t : ℝ, cexp (2 * I * k * t) * u t = I * k * V t - I * k * Wf M.q k t := by
    intro t
    have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (2 * I * k * s) * u s)
        (I * k * ((M.q s : ℂ) * cexp (2 * I * k * s)) -
          I * k * (u s ^ 2 * cexp (2 * I * k * s))) s := fun s =>
      ((hasDerivAt_cexp_lin (2 * I * k) s).mul (hud s)).congr_deriv (by ring)
    have iA : IntervalIntegrable (fun s : ℝ => I * k * ((M.q s : ℂ) * cexp (2 * I * k * s)))
        volume t 1 := (continuous_const.mul (hc.mul ce)).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun s : ℝ => I * k * (u s ^ 2 * cexp (2 * I * k * s)))
        volume t 1 := (continuous_const.mul cV0).intervalIntegrable _ _
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 1)
      (fun s _ => hF s) (iA.sub iB)
    rw [intervalIntegral.integral_sub iA iB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, u1, mul_zero, zero_sub] at ftc
    rw [hV]
    show _ = I * k * (∫ s in t..1, u s ^ 2 * cexp (2 * I * k * s)) -
      I * k * ∫ s in t..1, (M.q s : ℂ) * cexp (2 * I * k * s)
    linear_combination ftc
  -- the remainder
  have hR : Rem N M k = I * k * ∫ t in (0:ℝ)..1, u t ^ 2 * cexp (2 * I * k * t) := by
    have := rexact hZ.hμ N.hd N.hc1 N.h0 hZ.lb M.hd M.hc1 M.h0 hZ'.lb hk0
    rw [hu]
    show Fdat M.q k - Fdat N.q k - DF N.q (fun t => M.q t - N.q t) k = _
    have e : ∀ t : ℝ, udiff N.q M.q k t ^ 2 * Ef N.q k t =
        udiff N.q M.q k t ^ 2 * cexp (2 * I * k * t) := fun t => by rw [eN, Ef_q0]
    rw [this, intervalIntegral.integral_congr (fun t _ => e t)]
  have hpt : ∀ t : ℝ, u t ^ 2 * cexp (2 * I * k * t) =
      -(k : ℂ) ^ 2 * (cexp (-(2 * I * k) * t) *
        ((V t - Wf M.q k t) * (V t - Wf M.q k t))) := fun t => by
    have h1 : u t = cexp (-(2 * I * k) * t) * (I * (k * (V t - Wf M.q k t))) := by
      rw [show I * ((k : ℂ) * (V t - Wf M.q k t)) = I * k * V t - I * k * Wf M.q k t by ring,
        ← voc t, ← mul_assoc, hbe t, one_mul]
    calc u t ^ 2 * cexp (2 * I * k * t)
        = (cexp (-(2 * I * k) * t) * cexp (2 * I * k * t)) * cexp (-(2 * I * k) * t) * I ^ 2 *
            ((k : ℂ) * (V t - Wf M.q k t)) ^ 2 := by rw [h1]; ring
      _ = _ := by rw [hbe t, Complex.I_sq]; ring
  have hR2 : Rem N M k = -(I * (k : ℂ) ^ 3) * ∫ t in (0:ℝ)..1, cexp (-(2 * I * k) * t) *
      ((V t - Wf M.q k t) * (V t - Wf M.q k t)) := by
    rw [hR, intervalIntegral.integral_congr (fun t _ => hpt t),
      intervalIntegral.integral_const_mul]
    ring
  have hibp := W_ibp M.qc k
  have hT : -((k : ℂ) ^ 2 / 2) * (Wf M.q k 0 * Wf M.q k 0 -
      2 * ∫ t in (0:ℝ)..1, Wf M.q k t * (M.q t : ℂ)) =
      -(I * (k : ℂ) ^ 3) * ∫ t in (0:ℝ)..1, cexp (-(2 * I * k) * t) *
        (Wf M.q k t * Wf M.q k t) := by
    rw [← hibp]
    ring
  have j1 : IntervalIntegrable (fun t : ℝ => cexp (-(2 * I * k) * t) *
      ((V t - Wf M.q k t) * (V t - Wf M.q k t))) volume 0 1 :=
    (ceb.mul ((Vc.sub Wc).mul (Vc.sub Wc))).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun t : ℝ => cexp (-(2 * I * k) * t) *
      (Wf M.q k t * Wf M.q k t)) volume 0 1 := (ceb.mul (Wc.mul Wc)).intervalIntegrable _ _
  rw [hR2, hT, ← mul_sub, ← intervalIntegral.integral_sub j1 j2, norm_mul]
  have hn : ‖-(I * (k : ℂ) ^ 3)‖ = k ^ 3 := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hk]
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hVb : ∀ t ∈ Icc (0:ℝ) 1, ‖V t‖ ≤ U ^ 2 := fun t ht => by
    rw [hV]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 1) (C := U ^ 2)
      (f := fun s => u s ^ 2 * cexp (2 * I * k * s)) (fun s hs => by
        rw [uIoc_of_le ht.2] at hs
        rw [norm_mul, norm_cexp_2ik, mul_one, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hU s ⟨ht.1.trans hs.1.le, hs.2⟩) 2)
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith [ht.2])]
    nlinarith [sq_nonneg U, ht.1]
  have hWb : ∀ t ∈ Icc (0:ℝ) 1, ‖Wf M.q k t‖ ≤ H := fun t ht => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 1) (C := H)
      (f := fun s => (M.q s : ℂ) * cexp (2 * I * k * s)) (fun s hs => by
        rw [uIoc_of_le ht.2] at hs
        rw [norm_mul, norm_cexp_2ik, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hH s ⟨ht.1.trans hs.1.le, hs.2⟩)
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith [ht.2])]
    nlinarith [ht.1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := U ^ 4 + 2 * H * U ^ 2)
    (f := fun t => cexp (-(2 * I * k) * t) * ((V t - Wf M.q k t) * (V t - Wf M.q k t)) -
      cexp (-(2 * I * k) * t) * (Wf M.q k t * Wf M.q k t)) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' := Ioc_subset_Icc_self ht
        have e : cexp (-(2 * I * k) * t) * ((V t - Wf M.q k t) * (V t - Wf M.q k t)) -
            cexp (-(2 * I * k) * t) * (Wf M.q k t * Wf M.q k t) =
            cexp (-(2 * I * k) * t) * (V t * V t - 2 * (V t * Wf M.q k t)) := by ring
        rw [e, norm_mul, norm_cexp_m2ik, one_mul]
        have a := hVb t ht'
        have b := hWb t ht'
        calc ‖V t * V t - 2 * (V t * Wf M.q k t)‖
            ≤ ‖V t * V t‖ + ‖2 * (V t * Wf M.q k t)‖ := norm_sub_le _ _
          _ = ‖V t‖ * ‖V t‖ + 2 * (‖V t‖ * ‖Wf M.q k t‖) := by
              rw [norm_mul, norm_mul, norm_mul]; simp
          _ ≤ U ^ 2 * U ^ 2 + 2 * (U ^ 2 * H) := by
              have := mul_le_mul a a (norm_nonneg _) (sq_nonneg U)
              have := mul_le_mul a b (norm_nonneg _) (sq_nonneg U)
              linarith
          _ = U ^ 4 + 2 * H * U ^ 2 := by ring)
  simpa using this

end approx

end PaperVerify.IM2

#print axioms PaperVerify.IM2.rem_approx
