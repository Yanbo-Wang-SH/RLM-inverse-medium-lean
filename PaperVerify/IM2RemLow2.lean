import PaperVerify.IM2RemLow1

/-! # thm:remlower — the resonant quadratic term

`h = a b(x)(1 + cos 2Lx)`, `k = L + ξ`.  With `W(t) = ∫_t^1 h e^{2iks}`, `β₁ = ∫₀¹ b`:
`|W(0)² - 2∫₀¹ W h| ≥ a² β₁²/8` as soon as `48 B² |ξ| ≤ β₁²` and `400 B² ≤ β₁² L`
(`|b|, |b'| ≤ B` on `[0,1]`). -/

open MeasureTheory Set Filter Topology
open Complex (I)

namespace PaperVerify.IM2

open PaperVerify.RLM

local notation "cexp" => Complex.exp

/-- `T_ν(t) = ∫_t^1 b e^{iνs} ds` -/
noncomputable def Tf (b : ℝ → ℝ) (ν t : ℝ) : ℂ := ∫ s in t..1, (b s : ℂ) * cexp (I * ν * s)

/-- `h = a b (1 + cos 2Lx)` -/
noncomputable def hfun (b : ℝ → ℝ) (a L x : ℝ) : ℝ := a * (b x * (1 + Real.cos (2 * L * x)))

lemma nint_le {f : ℝ → ℂ} {C : ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := C)
    (f := f) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht; exact h t (Ioc_subset_Icc_self ht))
  simpa using this

lemma nint_le' {f : ℝ → ℂ} {C t0 : ℝ} (hC : 0 ≤ C) (ht0 : t0 ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) : ‖∫ t in t0..1, f t‖ ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t0) (b := 1) (C := C)
    (f := f) (fun t ht => by
      rw [uIoc_of_le ht0.2] at ht; exact h t ⟨ht0.1.trans ht.1.le, ht.2⟩)
  refine this.trans ?_
  rw [abs_of_nonneg (by linarith [ht0.2])]
  nlinarith [ht0.1]

/-- integration by parts on `[t₀, 1]` against `e^{iνx}` -/
lemma ibp_c {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (t0 : ℝ)
    {ν : ℝ} (hν : ν ≠ 0) :
    ∫ x in t0..1, u x * cexp (I * ν * x) =
      u 1 * (cexp (I * ν * ((1:ℝ) : ℂ)) / (I * ν)) - u t0 * (cexp (I * ν * t0) / (I * ν)) -
        1 / (I * ν) * ∫ x in t0..1, u' x * cexp (I * ν * x) := by
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := t0) (b := 1)
    (u := u) (u' := u')
    (v := fun x : ℝ => cexp (I * ν * x) / (I * ν)) (v' := fun x : ℝ => cexp (I * ν * x))
    (fun x _ => hu x) (fun x _ => hasDerivAt_expdiv hν x)
    (hu'.intervalIntegrable _ _) ((cont_exp ν).intervalIntegrable _ _)
  have e : ∫ x in t0..1, u' x * (cexp (I * ν * x) / (I * ν)) =
      1 / (I * ν) * ∫ x in t0..1, u' x * cexp (I * ν * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [ibp, e]

lemma osc_c_le {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) 1) {A A' : ℝ} (h1 : u 1 = 0) (hA : ‖u t0‖ ≤ A)
    (hA'0 : 0 ≤ A') (hA' : ∀ x ∈ Icc (0:ℝ) 1, ‖u' x‖ ≤ A') {ν : ℝ} (hν : ν ≠ 0) :
    ‖∫ x in t0..1, u x * cexp (I * ν * x)‖ ≤ (A + A') / |ν| := by
  have hνa : 0 < |ν| := abs_pos.2 hν
  have hn : ‖I * (ν : ℂ)‖ = |ν| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [ibp_c hu hu' t0 hν, h1, zero_mul, zero_sub]
  have b1 : ‖u t0 * (cexp (I * ν * t0) / (I * ν))‖ ≤ A / |ν| := by
    rw [norm_mul, norm_div, norm_exp_I, hn, mul_one_div]
    exact div_le_div_of_nonneg_right hA hνa.le
  have b2 : ‖1 / (I * (ν : ℂ)) * ∫ x in t0..1, u' x * cexp (I * ν * x)‖ ≤ A' / |ν| := by
    rw [norm_mul, norm_div, norm_one, hn, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hνa.le
    exact nint_le' hA'0 ht0 fun x hx => by rw [norm_mul, norm_exp_I, mul_one]; exact hA' x hx
  calc ‖-(u t0 * (cexp (I * ν * t0) / (I * ν))) -
        1 / (I * (ν : ℂ)) * ∫ x in t0..1, u' x * cexp (I * ν * x)‖
      ≤ ‖-(u t0 * (cexp (I * ν * t0) / (I * ν)))‖ +
        ‖1 / (I * (ν : ℂ)) * ∫ x in t0..1, u' x * cexp (I * ν * x)‖ := norm_sub_le _ _
    _ ≤ A / |ν| + A' / |ν| := by rw [norm_neg]; exact add_le_add b1 b2
    _ = (A + A') / |ν| := by ring

section T

variable {b : ℝ → ℝ} (hbc : Continuous b)
include hbc

lemma cont_bexp (ν : ℝ) : Continuous fun s : ℝ => (b s : ℂ) * cexp (I * ν * s) :=
  (Complex.continuous_ofReal.comp hbc).mul (cont_exp ν)

lemma hasDerivAt_Tf (ν t : ℝ) : HasDerivAt (Tf b ν) (-((b t : ℂ) * cexp (I * ν * t))) t :=
  hasDerivAt_back (cont_bexp hbc ν) t

lemma cont_Tf (ν : ℝ) : Continuous (Tf b ν) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Tf hbc ν x).continuousAt

omit hbc in
lemma Tf_one (ν : ℝ) : Tf b ν 1 = 0 := by unfold Tf; exact intervalIntegral.integral_same

omit hbc in
lemma Tf_le {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B) (ν : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖Tf b ν t‖ ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  exact nint_le' hB0 ht fun x hx => by
    rw [norm_mul, norm_exp_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hB x hx

lemma Tf_sub_le {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B) (ξ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖Tf b (2 * ξ) t - Tf b 0 t‖ ≤ 2 * |ξ| * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  unfold Tf
  rw [← intervalIntegral.integral_sub ((cont_bexp hbc _).intervalIntegrable _ _)
    ((cont_bexp hbc _).intervalIntegrable _ _)]
  refine nint_le' (by positivity) ht fun x hx => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show I * ((2 * ξ : ℝ) : ℂ) * (x : ℂ) = I * ((2 * ξ * x : ℝ) : ℂ) by push_cast; ring,
    show I * ((0 : ℝ) : ℂ) * (x : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * ξ * x)
  have h2 : ‖2 * ξ * x‖ ≤ 2 * |ξ| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx.1]
    have : |(2:ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [this]
    nlinarith [abs_nonneg ξ, hx.2]
  calc |b x| * ‖cexp (I * ((2 * ξ * x : ℝ) : ℂ)) - 1‖ ≤ B * (2 * |ξ|) :=
        mul_le_mul (hB x hx) (h1.trans h2) (norm_nonneg _) hB0
    _ = 2 * |ξ| * B := by ring

end T

lemma Tf_fast {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) {B : ℝ}
    (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B) (hB1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B) {ν : ℝ}
    (hν : ν ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖Tf b ν t‖ ≤ 2 * B / |ν| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have d1 : ∀ x, HasDerivAt (fun x => (b x : ℂ)) ((deriv b x : ℝ) : ℂ) x := fun x =>
    (((hb.differentiable (by norm_num)) x).hasDerivAt).ofReal_comp
  have := osc_c_le (u := fun x => (b x : ℂ)) (u' := fun x => ((deriv b x : ℝ) : ℂ)) d1
    (Complex.continuous_ofReal.comp (cont_deriv hb h0)) ht (A := B) (A' := B)
    (by simp [b_one h0])
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB t ht) hB0
    (fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB1 x hx) hν
  unfold Tf
  refine this.trans (le_of_eq ?_)
  ring

lemma Wf_dec {b : ℝ → ℝ} (hbc : Continuous b) (a L k t : ℝ) :
    Wf (hfun b a L) k t = (a : ℂ) * (Tf b (2 * k) t + 1 / 2 * Tf b (2 * k + 2 * L) t +
      1 / 2 * Tf b (2 * (k - L)) t) := by
  have hpt : ∀ s : ℝ, ((hfun b a L s : ℝ) : ℂ) * cexp (2 * I * k * s) =
      (a : ℂ) * ((b s : ℂ) * cexp (I * ((2 * k : ℝ) : ℂ) * s)) +
        (a : ℂ) * (1 / 2 * ((b s : ℂ) * cexp (I * ((2 * k + 2 * L : ℝ) : ℂ) * s))) +
        (a : ℂ) * (1 / 2 * ((b s : ℂ) * cexp (I * ((2 * (k - L) : ℝ) : ℂ) * s))) := by
    intro s
    rw [show I * ((2 * k : ℝ) : ℂ) * (s : ℂ) = 2 * I * k * s by push_cast; ring,
      show I * ((2 * k + 2 * L : ℝ) : ℂ) * (s : ℂ) = 2 * I * k * s + I * (2 * L * s) by
        push_cast; ring,
      show I * ((2 * (k - L) : ℝ) : ℂ) * (s : ℂ) = 2 * I * k * s + -(I * (2 * L * s)) by
        push_cast; ring, Complex.exp_add, Complex.exp_add]
    unfold hfun
    push_cast
    rw [cos_exp]
    ring
  have i1 := ((cont_bexp hbc (2 * k)).const_mul (a : ℂ)).intervalIntegrable (μ := volume) t 1
  have i2 := (((cont_bexp hbc (2 * k + 2 * L)).const_mul (1 / 2 : ℂ)).const_mul
    (a : ℂ)).intervalIntegrable (μ := volume) t 1
  have i3 := (((cont_bexp hbc (2 * (k - L))).const_mul (1 / 2 : ℂ)).const_mul
    (a : ℂ)).intervalIntegrable (μ := volume) t 1
  unfold Wf Tf
  rw [intervalIntegral.integral_congr (fun s _ => hpt s),
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  simp only [intervalIntegral.integral_const_mul]
  ring

end PaperVerify.IM2
