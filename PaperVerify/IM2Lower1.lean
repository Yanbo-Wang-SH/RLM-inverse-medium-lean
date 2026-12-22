import PaperVerify.IM2Lower0

/-! # sharpness examples, oscillatory integrals

For `b ∈ C⁴` vanishing outside `(0,1)` and `|b^{(i)}| ≤ B` on `[0,1]`:
* `osc2`: `|∫₀¹ b e^{iνx}| ≤ B/ν²` (two integrations by parts);
* `DF_osc_le`: `|DF(0)(a b cos(4K·))(k)| ≤ aB/(4K)` for `0 < k ≤ K`;
* `L2_osc_ge`: `∫₀¹ (a b cos(λ·))² ≥ (a²/2)(∫ b² - B²/λ)`. -/

open MeasureTheory Set Filter Topology
open Complex (I)

namespace PaperVerify.IM2

open PaperVerify.RLM

local notation "cexp" => Complex.exp

section endpoints

variable {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)
include hb h0

lemma b_zero : b 0 = 0 := h0 0 (fun h => lt_irrefl _ h.1)
omit hb in
lemma b_one : b 1 = 0 := h0 1 (fun h => lt_irrefl _ h.2)

lemma cont_deriv : Continuous (deriv b) := by
  have := cont_iter hb 1 (by norm_num)
  rwa [iteratedDeriv_one] at this

lemma deriv_zero_left : deriv b 0 = 0 := by
  have hc := cont_deriv hb h0
  have hneg : ∀ x ∈ Iio (0:ℝ), deriv b x = 0 := fun x hx => by
    have ev : b =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show x < 0 from hx)] with y hy
      exact h0 y (fun h => by linarith [h.1, (show y < 0 from hy)])
    rw [ev.deriv_eq]; exact deriv_const x 0
  have hcl : IsClosed {x | deriv b x = 0} := isClosed_eq hc continuous_const
  have h := hcl.closure_subset_iff.2 hneg
  exact h (by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl)

lemma deriv_zero_right : deriv b 1 = 0 := by
  have hc := cont_deriv hb h0
  have hneg : ∀ x ∈ Ioi (1:ℝ), deriv b x = 0 := fun x hx => by
    have ev : b =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show 1 < x from hx)] with y hy
      exact h0 y (fun h => by linarith [h.2, (show 1 < y from hy)])
    rw [ev.deriv_eq]; exact deriv_const x 0
  have hcl : IsClosed {x | deriv b x = 0} := isClosed_eq hc continuous_const
  have h := hcl.closure_subset_iff.2 hneg
  exact h (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)

end endpoints

lemma hasDerivAt_expdiv {ν : ℝ} (hν : ν ≠ 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (I * ν * x) / (I * ν)) (cexp (I * ν * x)) x := by
  have hIν : I * (ν : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hν)
  have h1 : HasDerivAt (fun y : ℂ => I * ν * y) (I * ν) (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).const_mul (I * (ν : ℂ))).congr_deriv (by ring)
  exact (((h1.cexp).comp_ofReal).div_const (I * ν)).congr_deriv
    (by rw [mul_div_assoc, div_self hIν, mul_one])

lemma cont_exp (ν : ℝ) : Continuous fun x : ℝ => cexp (I * ν * x) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma norm_exp_I (ν x : ℝ) : ‖cexp (I * ν * x)‖ = 1 := by
  rw [show I * (ν : ℂ) * (x : ℂ) = ((ν * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- one integration by parts against `e^{iνx}` -/
lemma ibp_exp {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (h0 : u 0 = 0) (h1 : u 1 = 0) {ν : ℝ} (hν : ν ≠ 0) :
    ∫ x in (0:ℝ)..1, (u x : ℂ) * cexp (I * ν * x) =
      -(1 / (I * ν)) * ∫ x in (0:ℝ)..1, (u' x : ℂ) * cexp (I * ν * x) := by
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
    (u := fun x => (u x : ℂ)) (u' := fun x => (u' x : ℂ))
    (v := fun x : ℝ => cexp (I * ν * x) / (I * ν)) (v' := fun x : ℝ => cexp (I * ν * x))
    (fun x _ => (hu x).ofReal_comp) (fun x _ => hasDerivAt_expdiv hν x)
    ((Complex.continuous_ofReal.comp hu').intervalIntegrable _ _)
    ((cont_exp ν).intervalIntegrable _ _)
  have e : ∫ x in (0:ℝ)..1, (u' x : ℂ) * (cexp (I * ν * x) / (I * ν)) =
      (1 / (I * ν)) * ∫ x in (0:ℝ)..1, (u' x : ℂ) * cexp (I * ν * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [ibp]
  simp only [h0, h1, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
  rw [e]; ring

lemma osc2 {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) {B : ℝ}
    (hB : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 2 b x| ≤ B) {ν : ℝ} (hν : ν ≠ 0) :
    ‖∫ x in (0:ℝ)..1, (b x : ℂ) * cexp (I * ν * x)‖ ≤ B / ν ^ 2 := by
  have d1 : ∀ x, HasDerivAt b (deriv b x) x := fun x =>
    ((hb.differentiable (by norm_num)) x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv b) (iteratedDeriv 2 b x) x := fun x => by
    have := hasDerivAt_iter hb 1 (by norm_num) x
    rwa [iteratedDeriv_one] at this
  have c2 : Continuous (iteratedDeriv 2 b) := cont_iter hb 2 (by norm_num)
  rw [ibp_exp d1 (cont_deriv hb h0) (b_zero hb h0) (b_one h0) hν,
    ibp_exp d2 c2 (deriv_zero_left hb h0) (deriv_zero_right hb h0) hν]
  have hX : ‖∫ x in (0:ℝ)..1, ((iteratedDeriv 2 b x : ℝ) : ℂ) * cexp (I * ν * x)‖ ≤ B := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := B)
      (f := fun x => ((iteratedDeriv 2 b x : ℝ) : ℂ) * cexp (I * ν * x)) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        rw [norm_mul, norm_exp_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hB x (Ioc_subset_Icc_self hx))
    simpa using this
  have hν2 : 0 < ν ^ 2 := by positivity
  have hn : ‖-(1 / (I * (ν : ℂ)))‖ = 1 / |ν| := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rw [← mul_assoc, norm_mul, norm_mul, hn]
  have e : 1 / |ν| * (1 / |ν|) = 1 / ν ^ 2 := by
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  rw [e]
  calc 1 / ν ^ 2 * ‖∫ x in (0:ℝ)..1, ((iteratedDeriv 2 b x : ℝ) : ℂ) * cexp (I * ν * x)‖
      ≤ 1 / ν ^ 2 * B := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = B / ν ^ 2 := by ring

lemma cos_exp (z : ℂ) : Complex.cos z = (cexp (I * z) + cexp (-(I * z))) / 2 := by
  rw [Complex.cos, show z * I = I * z by ring, show -z * I = -(I * z) by ring]

/-- `|DF(0)(a b cos(4K·))(k)| ≤ aB/(4K)` on `0 < k ≤ K` -/
lemma DF_osc_le {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)
    {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 2 b x| ≤ B) {a K k : ℝ} (ha : 0 ≤ a)
    (hK : 1 ≤ K) (hk0 : 0 < k) (hkK : k ≤ K) :
    ‖DF (fun _ => 0) (fun y => a * (b y * Real.cos (4 * K * y))) k‖ ≤ a * B / (4 * K) := by
  have hK0 : 0 < K := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have hν1 : (2 * k + 4 * K) ≠ 0 := by linarith
  have hν2 : (2 * k - 4 * K) ≠ 0 := by linarith
  have hpt : ∀ t : ℝ, ((a * (b t * Real.cos (4 * K * t)) : ℝ) : ℂ) * cexp (2 * I * k * t) =
      ((a / 2 : ℝ) : ℂ) * ((b t : ℂ) * cexp (I * ((2 * k + 4 * K : ℝ) : ℂ) * t)) +
        ((a / 2 : ℝ) : ℂ) * ((b t : ℂ) * cexp (I * ((2 * k - 4 * K : ℝ) : ℂ) * t)) := by
    intro t
    rw [show I * ((2 * k + 4 * K : ℝ) : ℂ) * (t : ℂ) = 2 * I * k * t + I * (4 * K * t) by
        push_cast; ring,
      show I * ((2 * k - 4 * K : ℝ) : ℂ) * (t : ℂ) = 2 * I * k * t + -(I * (4 * K * t)) by
        push_cast; ring, Complex.exp_add, Complex.exp_add]
    push_cast
    rw [cos_exp]
    ring
  have c1 : Continuous fun t : ℝ => (b t : ℂ) * cexp (I * ((2 * k + 4 * K : ℝ) : ℂ) * t) :=
    (Complex.continuous_ofReal.comp hb.continuous).mul (cont_exp _)
  have c2 : Continuous fun t : ℝ => (b t : ℂ) * cexp (I * ((2 * k - 4 * K : ℝ) : ℂ) * t) :=
    (Complex.continuous_ofReal.comp hb.continuous).mul (cont_exp _)
  have i1 : IntervalIntegrable (fun t : ℝ => ((a / 2 : ℝ) : ℂ) *
      ((b t : ℂ) * cexp (I * ((2 * k + 4 * K : ℝ) : ℂ) * t))) volume 0 1 :=
    (continuous_const.mul c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => ((a / 2 : ℝ) : ℂ) *
      ((b t : ℂ) * cexp (I * ((2 * k - 4 * K : ℝ) : ℂ) * t))) volume 0 1 :=
    (continuous_const.mul c2).intervalIntegrable _ _
  have o1 := osc2 hb h0 hB hν1
  have o2 := osc2 hb h0 hB hν2
  have q1 : B / (2 * k + 4 * K) ^ 2 ≤ B / (2 * K) ^ 2 :=
    div_le_div_of_nonneg_left hB0 (by positivity) (by nlinarith)
  have q2 : B / (2 * k - 4 * K) ^ 2 ≤ B / (2 * K) ^ 2 :=
    div_le_div_of_nonneg_left hB0 (by positivity) (by nlinarith)
  rw [DF_q0, intervalIntegral.integral_congr (fun t _ => hpt t),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, norm_mul]
  have hn : ‖-(I * (k : ℂ))‖ = k := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk0]
  have ha2 : ‖((a / 2 : ℝ) : ℂ)‖ = a / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hn]
  have hsum : ‖((a / 2 : ℝ) : ℂ) * (∫ t in (0:ℝ)..1,
        (b t : ℂ) * cexp (I * ((2 * k + 4 * K : ℝ) : ℂ) * t)) +
      ((a / 2 : ℝ) : ℂ) * ∫ t in (0:ℝ)..1,
        (b t : ℂ) * cexp (I * ((2 * k - 4 * K : ℝ) : ℂ) * t)‖ ≤
      a / 2 * (B / (2 * K) ^ 2) + a / 2 * (B / (2 * K) ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, ha2]
      exact mul_le_mul_of_nonneg_left (o1.trans q1) (by positivity)
    · rw [norm_mul, ha2]
      exact mul_le_mul_of_nonneg_left (o2.trans q2) (by positivity)
  calc k * _ ≤ K * (a / 2 * (B / (2 * K) ^ 2) + a / 2 * (B / (2 * K) ^ 2)) :=
        mul_le_mul hkK hsum (norm_nonneg _) hK0.le
    _ = a * B / (4 * K) := by field_simp; ring

/-- `∫₀¹ (a b cos(λ·))² ≥ (a²/2)(∫ b² - B²/λ)` -/
lemma L2_osc_ge {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)
    {B : ℝ} (hB0 : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B) (hB1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B)
    (a : ℝ) {lam : ℝ} (hl : 0 < lam) :
    a ^ 2 / 2 * ((∫ x in (0:ℝ)..1, b x ^ 2) - B ^ 2 / lam) ≤
      ∫ x in (0:ℝ)..1, (a * (b x * Real.cos (lam * x))) ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hB0 0 (left_mem_Icc.2 zero_le_one))
  have d1 : ∀ x, HasDerivAt b (deriv b x) x := fun x =>
    ((hb.differentiable (by norm_num)) x).hasDerivAt
  have hc1 := cont_deriv hb h0
  have hu : ∀ x, HasDerivAt (fun x => b x ^ 2) (2 * b x * deriv b x) x := fun x =>
    ((d1 x).pow 2).congr_deriv (by norm_num)
  have hv : ∀ x, HasDerivAt (fun y : ℝ => Real.sin (2 * lam * y) / (2 * lam))
      (Real.cos (2 * lam * x)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 2 * lam * y) (2 * lam) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * lam)
    have h2 : HasDerivAt (fun y : ℝ => Real.sin (2 * lam * y))
        (Real.cos (2 * lam * x) * (2 * lam)) x := (Real.hasDerivAt_sin (2 * lam * x)).comp x h1
    exact (h2.div_const (2 * lam)).congr_deriv (by field_simp)
  have cc : Continuous fun x : ℝ => Real.cos (2 * lam * x) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have cs : Continuous fun x : ℝ => Real.sin (2 * lam * x) / (2 * lam) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _
  have cu' : Continuous fun x => 2 * b x * deriv b x := (continuous_const.mul hb.continuous).mul hc1
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
    (u := fun x => b x ^ 2) (u' := fun x => 2 * b x * deriv b x)
    (v := fun y : ℝ => Real.sin (2 * lam * y) / (2 * lam))
    (v' := fun x : ℝ => Real.cos (2 * lam * x))
    (fun x _ => hu x) (fun x _ => hv x) (cu'.intervalIntegrable _ _) (cc.intervalIntegrable _ _)
  simp only [b_zero hb h0, b_one h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero, zero_sub] at ibp
  have hbd : |∫ x in (0:ℝ)..1, 2 * b x * deriv b x * (Real.sin (2 * lam * x) / (2 * lam))| ≤
      B ^ 2 / lam := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (C := B ^ 2 / lam)
      (f := fun x => 2 * b x * deriv b x * (Real.sin (2 * lam * x) / (2 * lam))) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        have hx' := Ioc_subset_Icc_self hx
        have s := Real.abs_sin_le_one (2 * lam * x)
        have e1 := hB0 x hx'
        have e2 := hB1 x hx'
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity :
          (0:ℝ) < 2 * lam), abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have e3 : |b x| * |deriv b x| ≤ B * B := mul_le_mul e1 e2 (abs_nonneg _) hB
        calc 2 * |b x| * |deriv b x| * (|Real.sin (2 * lam * x)| / (2 * lam))
            ≤ 2 * (B * B) * (1 / (2 * lam)) := by
              rw [mul_assoc 2]
              exact mul_le_mul (mul_le_mul_of_nonneg_left e3 (by norm_num))
                (div_le_div_of_nonneg_right s (by positivity))
                (by positivity) (by positivity)
          _ = B ^ 2 / lam := by field_simp)
    simpa using this
  have ib2 : IntervalIntegrable (fun x => a ^ 2 / 2 * b x ^ 2) volume 0 1 :=
    (continuous_const.mul (hb.continuous.pow 2)).intervalIntegrable _ _
  have ib3 : IntervalIntegrable (fun x => a ^ 2 / 2 * (b x ^ 2 * Real.cos (2 * lam * x)))
      volume 0 1 :=
    (continuous_const.mul ((hb.continuous.pow 2).mul cc)).intervalIntegrable _ _
  have hpt : ∀ x : ℝ, (a * (b x * Real.cos (lam * x))) ^ 2 =
      a ^ 2 / 2 * b x ^ 2 + a ^ 2 / 2 * (b x ^ 2 * Real.cos (2 * lam * x)) := fun x => by
    rw [show 2 * lam * x = 2 * (lam * x) by ring, Real.cos_two_mul]; ring
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_add ib2 ib3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp]
  have h3 := (abs_le.1 hbd).2
  have ha : 0 ≤ a ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 ha]

end PaperVerify.IM2

#print axioms PaperVerify.IM2.DF_osc_le
#print axioms PaperVerify.IM2.L2_osc_ge
