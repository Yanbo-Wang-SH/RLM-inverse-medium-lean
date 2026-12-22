import PaperVerify.RLMPlanchPhys

/-! # thm:rem — two media: `P = p + p̃`, `u = p̃ - p`, uniform pointwise bounds

For `q, q̃ ∈ InZ(μ,Q)` and `|k| ≥ 1`, on `[0,1]`:
`|P - (ν+ν̃)| ≤ 2H/|k|`, `|P' - (ν+ν̃)'| ≤ 2H₁/|k|`, `Re P ≥ 2μ/E`, `|φ₊φ̃₊| ≥ 1/E`, ... -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

/-! ### elementary complex inequalities -/

lemma norm_inv_sub_inv_le {a b : ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : α ≤ ‖a‖)
    (hb : β ≤ ‖b‖) : ‖1 / a - 1 / b‖ ≤ ‖a - b‖ / (α * β) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hα ha)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hβ hb)
  rw [show 1 / a - 1 / b = (b - a) / (a * b) by field_simp, norm_div, norm_mul, norm_sub_rev]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (mul_le_mul ha hb hβ.le (norm_nonneg _))

lemma norm_quot_sq_sub_le {a b a' b' : ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : α ≤ ‖a‖)
    (hb : β ≤ ‖b‖) :
    ‖a' / a ^ 2 - b' / b ^ 2‖ ≤ ‖a' - b'‖ / α ^ 2 + ‖b'‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) / (α ^ 2 * β ^ 2) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hα ha)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hβ hb)
  have e : a' / a ^ 2 - b' / b ^ 2 = (a' - b') / a ^ 2 + b' * ((b - a) * (b + a)) / (a ^ 2 * b ^ 2) := by
    field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_left₀ hα.le ha 2)
  · rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev b a]
    refine div_le_div₀ (by positivity) ?_ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hα.le ha 2) (pow_le_pow_left₀ hβ.le hb 2) (by positivity)
        (by positivity))
    gcongr
    calc ‖b + a‖ ≤ ‖b‖ + ‖a‖ := norm_add_le _ _
      _ = ‖a‖ + ‖b‖ := add_comm _ _

/-! ### the two-media quantities -/

variable (M M' : Med)

/-- `h = q̃ - q` and `h'` -/
noncomputable def hd (x : ℝ) : ℝ := M'.q x - M.q x
noncomputable def hd1 (x : ℝ) : ℝ := M'.q1 x - M.q1 x
/-- `P = p + p̃` -/
noncomputable def PP (k x : ℝ) : ℂ := imp M.q k x + imp M'.q k x
/-- `P'` -/
noncomputable def PP' (k x : ℝ) : ℂ :=
  (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) + (I * k * (1 + M'.q x) - I * k * imp M'.q k x ^ 2)
/-- `Σ = ν + ν̃` and `Σ'` -/
noncomputable def Sg (x : ℝ) : ℝ := nu M.q x + nu M'.q x
noncomputable def Sg' (x : ℝ) : ℝ := nu' M.q M.q1 x + nu' M'.q M'.q1 x
/-- `φ₊ φ̃₊` -/
noncomputable def jj (k x : ℝ) : ℂ := jost M.q k x * jost M'.q k x

lemma hasDerivAt_hd (x : ℝ) : HasDerivAt (hd M M') (hd1 M M' x) x := (M'.hd x).sub (M.hd x)

lemma hd_one : hd M M' 1 = 0 := by
  simp [hd, M.h0 1 (by simp), M'.h0 1 (by simp)]

lemma hasDerivAt_PP {k : ℝ} (hk : k ≠ 0) (x : ℝ) : HasDerivAt (PP M M' k) (PP' M M' k x) x :=
  (hasDerivAt_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x).add
    (hasDerivAt_imp M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk x)

lemma hasDerivAt_jj {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (jj M M' k) (I * k * PP M M' k x * jj M M' k x) x := by
  have hc := M.qc
  have hc' := M'.qc
  have h1 := (hasDerivAt_jost hc M.h0 (k := k) x).mul (hasDerivAt_jost hc' M'.h0 (k := k) x)
  have e : I * k * PP M M' k x * jj M M' k x =
      jost' M.q k x * jost M'.q k x + jost M.q k x * jost' M'.q k x := by
    rw [jost'_eq M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x, jost'_eq M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk x]
    simp only [PP, jj]; ring
  rw [e]; exact h1

lemma continuous_PP {k : ℝ} (hk : k ≠ 0) : Continuous (PP M M' k) :=
  (continuous_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk).add (continuous_imp M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk)

lemma continuous_PP' {k : ℝ} (hk : k ≠ 0) : Continuous (PP' M M' k) := by
  have h1 := continuous_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk
  have h2 := continuous_imp M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk
  have q1 : Continuous fun x => (M.q x : ℂ) := Complex.continuous_ofReal.comp M.qc
  have q2 : Continuous fun x => (M'.q x : ℂ) := Complex.continuous_ofReal.comp M'.qc
  have c : Continuous fun _ : ℝ => I * (k:ℂ) := continuous_const
  exact ((c.mul (continuous_const.add q1)).sub (c.mul (h1.pow 2))).add
    ((c.mul (continuous_const.add q2)).sub (c.mul (h2.pow 2)))

lemma continuous_jj (k : ℝ) : Continuous (jj M M' k) :=
  (continuous_jost M.qc M.h0).mul (continuous_jost M'.qc M'.h0)

lemma continuous_hd : Continuous (hd M M') := M'.qc.sub M.qc
lemma continuous_hd1 : Continuous (hd1 M M') := M'.hc1.sub M.hc1

variable {M M'} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

lemma PP_sub_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖PP M M' k x - Sg M M' x‖ ≤ 2 * Med.Hbar μ Q / |k| := by
  have h1 := M.imp_sub_nu_le hZ hk hx
  have h2 := M'.imp_sub_nu_le hZ' hk hx
  have e : PP M M' k x - (Sg M M' x : ℂ) = (imp M.q k x - nu M.q x) + (imp M'.q k x - nu M'.q x) := by
    simp only [PP, Sg]; push_cast; ring
  rw [e]
  calc _ ≤ ‖imp M.q k x - nu M.q x‖ + ‖imp M'.q k x - nu M'.q x‖ := norm_add_le _ _
    _ ≤ Med.Hbar μ Q / |k| + Med.Hbar μ Q / |k| := add_le_add h1 h2
    _ = _ := by ring

lemma PP'_sub_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖PP' M M' k x - Sg' M M' x‖ ≤ 2 * Med.H1bar μ Q / |k| := by
  have h1 := M.imp_deriv_sub_le hZ hk hx
  have h2 := M'.imp_deriv_sub_le hZ' hk hx
  have e : PP' M M' k x - (Sg' M M' x : ℂ) =
      ((I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) - nu' M.q M.q1 x) +
      ((I * k * (1 + M'.q x) - I * k * imp M'.q k x ^ 2) - nu' M'.q M'.q1 x) := by
    simp only [PP', Sg']; push_cast; ring
  rw [e]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Med.H1bar μ Q / |k| + Med.H1bar μ Q / |k| := add_le_add h1 h2
    _ = _ := by ring

lemma PP_re_ge {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 * μ / Med.Ebar μ Q ≤ (PP M M' k x).re := by
  have h1 := M.imp_re_ge hZ hk hx
  have h2 := M'.imp_re_ge hZ' hk hx
  simp only [PP, Complex.add_re]
  linarith [show 2 * μ / Med.Ebar μ Q = μ / Med.Ebar μ Q + μ / Med.Ebar μ Q by ring]

lemma PP_norm_ge {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 * μ / Med.Ebar μ Q ≤ ‖PP M M' k x‖ :=
  (PP_re_ge hZ hZ' hk hx).trans (Complex.re_le_norm _)

lemma jj_norm_ge {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    1 / Med.Ebar μ Q ≤ ‖jj M M' k x‖ := by
  have h1 := M.jost_ge hZ hk hx
  have h2 := M'.jost_ge hZ' hk hx
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  rw [jj, norm_mul]
  calc 1 / Med.Ebar μ Q = (1 / Real.sqrt (Med.Ebar μ Q)) * (1 / Real.sqrt (Med.Ebar μ Q)) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hE.le]
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

lemma jj_norm_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖jj M M' k x‖ ≤ Med.Ebar μ Q / μ := by
  have h1 := M.jost_le hZ hk hx
  have h2 := M'.jost_le hZ' hk hx
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hμ := hZ.hμ
  rw [jj, norm_mul]
  calc _ ≤ Real.sqrt (Med.Ebar μ Q / μ) * Real.sqrt (Med.Ebar μ Q / μ) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

lemma Sg_ge (x : ℝ) : 2 * Real.sqrt μ ≤ Sg M M' x := by
  have := hZ.nu_ge x; have := hZ'.nu_ge x; simp only [Sg]; linarith

lemma Sg_le (x : ℝ) : Sg M M' x ≤ 2 * Med.Nbar Q := by
  have := hZ.nu_le x; have := hZ'.nu_le x; simp only [Sg]; linarith

omit hZ' in
lemma nu'_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |nu' M.q M.q1 x| ≤ Q / (2 * Real.sqrt μ) := by
  have hn := hZ.nu_ge x
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hZ.hμ
  rw [nu', abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * nu M.q x)]
  exact div_le_div₀ hZ.hQ (hZ.b1 x hx) (by positivity) (by linarith)

lemma Sg'_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |Sg' M M' x| ≤ Q / Real.sqrt μ := by
  have h1 := nu'_le hZ hx
  have h2 := nu'_le hZ' hx
  simp only [Sg']
  calc _ ≤ |nu' M.q M.q1 x| + |nu' M'.q M'.q1 x| := abs_add_le _ _
    _ ≤ Q / (2 * Real.sqrt μ) + Q / (2 * Real.sqrt μ) := add_le_add h1 h2
    _ = _ := by field_simp; ring

/-! ### the decomposition `u = h/P + u_w` (thm:rem, Step 2) -/

variable (M M') in
/-- `(h/P)'` -/
noncomputable def dHP (k s : ℝ) : ℂ :=
  ((hd1 M M' s : ℂ) * PP M M' k s - (hd M M' s : ℂ) * PP' M M' k s) / PP M M' k s ^ 2

variable (M M') in
/-- `u_w(x) = ∫_x^1 (h/P)'(s) Φ(x,s) ds`, `Φ(x,s) = φφ̃(s)/φφ̃(x)` -/
noncomputable def uw (k x : ℝ) : ℂ := (∫ s in x..1, dHP M M' k s * jj M M' k s) / jj M M' k x

omit hZ hZ' in
lemma jj_ne {k : ℝ} (hk : k ≠ 0) (x : ℝ) : jj M M' k x ≠ 0 :=
  mul_ne_zero (jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x)
    (jost_ne_zero M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk x)

lemma PP_ne {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : PP M M' k x ≠ 0 := by
  intro h
  have := PP_re_ge hZ hZ' hk hx
  rw [h, Complex.zero_re] at this
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have : 0 < 2 * μ / Med.Ebar μ Q := by have := hZ.hμ; positivity
  linarith

lemma continuousOn_dHP {k : ℝ} (hk : k ≠ 0) : ContinuousOn (dHP M M' k) (Icc 0 1) := by
  have h1 : Continuous fun s => (hd1 M M' s : ℂ) := Complex.continuous_ofReal.comp (continuous_hd1 M M')
  have h2 : Continuous fun s => (hd M M' s : ℂ) := Complex.continuous_ofReal.comp (continuous_hd M M')
  have hP := continuous_PP M M' hk
  have hP' := continuous_PP' M M' hk
  exact ((h1.mul hP).sub (h2.mul hP')).continuousOn.div (hP.pow 2).continuousOn
    fun s hs => pow_ne_zero 2 (PP_ne hZ hZ' hk hs)

/-- **Step 2 (decomposition)**: `u = h/P + u_w` on `[0,1]` -/
theorem u_decomp_phys {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    udiff M.q M'.q k x = (hd M M' x : ℂ) / PP M M' k x + uw M M' k x := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hIk : I * (k:ℂ) ≠ 0 := mul_ne_zero I_ne_zero hk'
  have hsub : uIcc x 1 ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl
  have hrep := udiff_repr hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk x
  -- integration by parts
  set f : ℝ → ℂ := fun s => (hd M M' s : ℂ) / (I * k * PP M M' k s)
  have hf : ∀ s ∈ uIcc x 1, HasDerivAt f (dHP M M' k s / (I * k)) s := by
    intro s hs
    have hPs := PP_ne hZ hZ' hk (hsub hs)
    have h1 := ((hasDerivAt_hd M M' s).ofReal_comp).div
      ((hasDerivAt_PP M M' hk s).const_mul (I * (k:ℂ))) (mul_ne_zero hIk hPs)
    refine h1.congr_deriv ?_
    simp only [dHP]
    field_simp
  have hg : ∀ s ∈ uIcc x 1, HasDerivAt (jj M M' k) (I * k * PP M M' k s * jj M M' k s) s :=
    fun s _ => hasDerivAt_jj M M' hk s
  have hfi : IntervalIntegrable (fun s => dHP M M' k s / (I * k)) volume x 1 :=
    ((continuousOn_dHP hZ hZ' hk).mono hsub |>.div_const _).intervalIntegrable
  have hgi : IntervalIntegrable (fun s => I * k * PP M M' k s * jj M M' k s) volume x 1 :=
    ((continuous_const.mul (continuous_PP M M' hk)).mul (continuous_jj M M' k)).intervalIntegrable _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hfi hgi
  have hL : ∫ s in x..1, f s * (I * k * PP M M' k s * jj M M' k s) =
      ∫ s in x..1, ((M'.q s - M.q s : ℝ) : ℂ) * (jost M.q k s * jost M'.q k s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hPs := PP_ne hZ hZ' hk (hsub hs)
    have hA : I * (k:ℂ) * PP M M' k s ≠ 0 := mul_ne_zero hIk hPs
    calc f s * (I * k * PP M M' k s * jj M M' k s)
        = (hd M M' s : ℂ) * jj M M' k s * ((I * k * PP M M' k s) / (I * k * PP M M' k s)) := by
          simp only [f]; ring
      _ = _ := by rw [div_self hA, mul_one]; simp only [hd, jj]
  have hf1 : f 1 = 0 := by simp [f, hd_one]
  rw [hL, hf1, zero_mul, zero_sub] at hparts
  have hint : ∫ s in x..1, dHP M M' k s / (I * k) * jj M M' k s =
      (∫ s in x..1, dHP M M' k s * jj M M' k s) / (I * k) := by
    have e : ∀ s, dHP M M' k s / (I * k) * jj M M' k s = dHP M M' k s * jj M M' k s / (I * k) :=
      fun s => by ring
    simp_rw [e]
    exact intervalIntegral.integral_div _ _
  rw [hint] at hparts
  rw [hparts] at hrep
  have hj := jj_ne (M := M) (M' := M') hk x
  have hj1 := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
  have hj2 := jost_ne_zero M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk x
  have hPx := PP_ne hZ hZ' hk hx
  have key : jj M M' k x * udiff M.q M'.q k x = jj M M' k x * ((hd M M' x : ℂ) / PP M M' k x + uw M M' k x) := by
    rw [show jj M M' k x * udiff M.q M'.q k x = jost M.q k x * jost M'.q k x * udiff M.q M'.q k x from rfl,
      hrep]
    simp only [uw, f, jj]
    field_simp
    ring
  exact mul_left_cancel₀ hj key

/-! ### pointwise bounds for `(h/P)'` and `u_w` -/

variable (M M') in
/-- `g₀ = (h/Σ)'` (independent of `k`) -/
noncomputable def g0 (s : ℝ) : ℝ :=
  (hd1 M M' s * Sg M M' s - hd M M' s * Sg' M M' s) / Sg M M' s ^ 2

/-- `α = 2μ/E` (lower bound of `|P|`) -/
noncomputable def alP (μ Q : ℝ) : ℝ := 2 * μ / Med.Ebar μ Q

/-- the constant in `|(h/P)' - (h/Σ)'| ≤ C_ρ (|h|+|h'|)/|k|` -/
noncomputable def Crho (μ Q : ℝ) : ℝ :=
  2 * Med.Hbar μ Q / (alP μ Q * (2 * Real.sqrt μ)) +
  (2 * Med.H1bar μ Q / alP μ Q ^ 2 + Q / Real.sqrt μ * (2 * Med.Hbar μ Q *
    (4 * Med.Nbar Q + 2 * Med.Hbar μ Q)) / (alP μ Q ^ 2 * (2 * Real.sqrt μ) ^ 2))

/-- the constant in `|(h/P)'| ≤ C (|h|+|h'|)` -/
noncomputable def CdHP (μ Q : ℝ) : ℝ :=
  1 / alP μ Q + (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 2

lemma alP_pos : 0 < alP μ Q := by
  have := hZ.hμ; unfold alP Med.Ebar; positivity

omit hZ' in
lemma Hbar_nonneg : 0 ≤ Med.Hbar μ Q := by
  have := hZ.hμ; have := hZ.hQ
  have : 0 ≤ Med.C1bar μ Q := by
    unfold Med.C1bar Med.Cmbar; have := Med.Nbar_pos hZ.hQ; have := hZ.Abar_nonneg; positivity
  unfold Med.Hbar; have := Med.Nbar_pos hZ.hQ; positivity

omit hZ' in
lemma H1bar_nonneg : 0 ≤ Med.H1bar μ Q := by
  have := hZ.hμ; have := hZ.hQ
  have : 0 ≤ Med.Cmbar μ Q := by
    unfold Med.Cmbar; have := Med.Nbar_pos hZ.hQ; have := hZ.Abar_nonneg; positivity
  have : 0 ≤ Med.C2bar μ Q := by
    unfold Med.C2bar; have := Med.C3bar_nonneg hZ; have := Med.Nbar_pos hZ.hQ
    have := hZ.Abar_nonneg; positivity
  unfold Med.H1bar; have := hZ.Abar_nonneg; positivity

lemma PP_norm_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖PP M M' k x‖ ≤ 2 * Med.Nbar Q + 2 * Med.Hbar μ Q := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have h1 := PP_sub_le hZ hZ' hk0 hx
  have h2 := Sg_le hZ hZ' x
  have hS0 : 0 ≤ Sg M M' x := by have := Sg_ge hZ hZ' x; have := Real.sqrt_nonneg μ; linarith
  have hH := Hbar_nonneg hZ
  have h3 : 2 * Med.Hbar μ Q / |k| ≤ 2 * Med.Hbar μ Q := div_le_self (by positivity) hk
  calc ‖PP M M' k x‖ = ‖(PP M M' k x - Sg M M' x) + (Sg M M' x : ℂ)‖ := by ring_nf
    _ ≤ ‖PP M M' k x - Sg M M' x‖ + ‖(Sg M M' x : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * Med.Hbar μ Q + 2 * Med.Nbar Q := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]; linarith
    _ = _ := by ring

lemma PP'_norm_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖PP' M M' k x‖ ≤ Q / Real.sqrt μ + 2 * Med.H1bar μ Q := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have h1 := PP'_sub_le hZ hZ' hk0 hx
  have h2 := Sg'_le hZ hZ' hx
  have hH := H1bar_nonneg hZ
  have h3 : 2 * Med.H1bar μ Q / |k| ≤ 2 * Med.H1bar μ Q := div_le_self (by positivity) hk
  calc ‖PP' M M' k x‖ = ‖(PP' M M' k x - Sg' M M' x) + (Sg' M M' x : ℂ)‖ := by ring_nf
    _ ≤ ‖PP' M M' k x - Sg' M M' x‖ + ‖(Sg' M M' x : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * Med.H1bar μ Q + Q / Real.sqrt μ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    _ = _ := by ring

lemma dHP_norm_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖dHP M M' k x‖ ≤ CdHP μ Q * (|hd1 M M' x| + |hd M M' x|) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hα := alP_pos hZ hZ'
  have hP : alP μ Q ≤ ‖PP M M' k x‖ := PP_norm_ge hZ hZ' hk0 hx
  have hP' := PP'_norm_le hZ hZ' hk hx
  have hPpos : 0 < ‖PP M M' k x‖ := lt_of_lt_of_le hα hP
  have hc1 : 0 ≤ Q / Real.sqrt μ + 2 * Med.H1bar μ Q := by
    have := hZ.hQ; have := H1bar_nonneg hZ; positivity
  have e : dHP M M' k x = (hd1 M M' x : ℂ) / PP M M' k x - (hd M M' x : ℂ) * PP' M M' k x / PP M M' k x ^ 2 := by
    have := norm_pos_iff.1 hPpos
    simp only [dHP]; field_simp
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have t1 : |hd1 M M' x| / ‖PP M M' k x‖ ≤ 1 / alP μ Q * |hd1 M M' x| := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hα hP) (abs_nonneg _)
  have t2 : |hd M M' x| * ‖PP' M M' k x‖ / ‖PP M M' k x‖ ^ 2 ≤
      (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 2 * |hd M M' x| := by
    rw [div_le_iff₀ (by positivity)]
    calc |hd M M' x| * ‖PP' M M' k x‖ ≤ |hd M M' x| * (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) :=
          mul_le_mul_of_nonneg_left hP' (abs_nonneg _)
      _ = (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 2 * |hd M M' x| * alP μ Q ^ 2 := by
          field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ 1 / alP μ Q * |hd1 M M' x| + (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 2 * |hd M M' x| :=
        add_le_add t1 t2
    _ ≤ (1 / alP μ Q + (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 2) *
          (|hd1 M M' x| + |hd M M' x|) := by
        have := abs_nonneg (hd1 M M' x); have := abs_nonneg (hd M M' x)
        have : 0 ≤ 1 / alP μ Q := by positivity
        have : 0 ≤ (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 2 := by positivity
        nlinarith
    _ = _ := rfl

lemma dHP_sub_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖dHP M M' k x - g0 M M' x‖ ≤ Crho μ Q * (|hd1 M M' x| + |hd M M' x|) / |k| := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := by linarith
  have hα := alP_pos hZ hZ'
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hZ.hμ
  have hβ : 0 < 2 * Real.sqrt μ := by positivity
  have hP : alP μ Q ≤ ‖PP M M' k x‖ := PP_norm_ge hZ hZ' hk0 hx
  have hS := Sg_ge hZ hZ' x
  have hSn : 2 * Real.sqrt μ ≤ ‖(Sg M M' x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hS
  have hP0 : PP M M' k x ≠ 0 := PP_ne hZ hZ' hk0 hx
  have hS0 : (Sg M M' x : ℂ) ≠ 0 := by exact_mod_cast (show Sg M M' x ≠ 0 by linarith)
  have e : dHP M M' k x - g0 M M' x =
      (hd1 M M' x : ℂ) * (1 / PP M M' k x - 1 / (Sg M M' x : ℂ)) -
      (hd M M' x : ℂ) * (PP' M M' k x / PP M M' k x ^ 2 - (Sg' M M' x : ℂ) / (Sg M M' x : ℂ) ^ 2) := by
    simp only [dHP, g0]; push_cast; field_simp; ring
  have i1 := norm_inv_sub_inv_le hα hβ hP hSn
  have i2 := norm_quot_sq_sub_le (a' := PP' M M' k x) (b' := (Sg' M M' x : ℂ)) hα hβ hP hSn
  have hPS := PP_sub_le hZ hZ' hk0 hx
  have hPS' := PP'_sub_le hZ hZ' hk0 hx
  have hPn := PP_norm_le hZ hZ' hk hx
  have hSl := Sg_le hZ hZ' x
  have hSg' : ‖(Sg' M M' x : ℂ)‖ ≤ Q / Real.sqrt μ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Sg'_le hZ hZ' hx
  have hH := Hbar_nonneg hZ
  have hH1 := H1bar_nonneg hZ
  have hQ := hZ.hQ
  have hN := Med.Nbar_pos hQ
  have hSn' : ‖(Sg M M' x : ℂ)‖ ≤ 2 * Med.Nbar Q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hSl
  set c1 := 2 * Med.Hbar μ Q / (alP μ Q * (2 * Real.sqrt μ)) with hc1
  set c2 := 2 * Med.H1bar μ Q / alP μ Q ^ 2 + Q / Real.sqrt μ * (2 * Med.Hbar μ Q *
        (4 * Med.Nbar Q + 2 * Med.Hbar μ Q)) / (alP μ Q ^ 2 * (2 * Real.sqrt μ) ^ 2) with hc2
  have hc1n : 0 ≤ c1 := by rw [hc1]; positivity
  have hc2n : 0 ≤ c2 := by rw [hc2]; positivity
  have f1 : ‖1 / PP M M' k x - 1 / (Sg M M' x : ℂ)‖ ≤ c1 / |k| := by
    refine i1.trans ?_
    calc ‖PP M M' k x - (Sg M M' x : ℂ)‖ / (alP μ Q * (2 * Real.sqrt μ))
        ≤ (2 * Med.Hbar μ Q / |k|) / (alP μ Q * (2 * Real.sqrt μ)) :=
          div_le_div_of_nonneg_right hPS (by positivity)
      _ = c1 / |k| := by rw [hc1]; ring
  have f2 : ‖PP' M M' k x / PP M M' k x ^ 2 - (Sg' M M' x : ℂ) / (Sg M M' x : ℂ) ^ 2‖ ≤ c2 / |k| := by
    refine i2.trans ?_
    have hsum : ‖PP M M' k x‖ + ‖(Sg M M' x : ℂ)‖ ≤ 4 * Med.Nbar Q + 2 * Med.Hbar μ Q := by linarith
    have num : ‖(Sg' M M' x : ℂ)‖ * (‖PP M M' k x - (Sg M M' x : ℂ)‖ * (‖PP M M' k x‖ + ‖(Sg M M' x : ℂ)‖)) ≤
        Q / Real.sqrt μ * (2 * Med.Hbar μ Q / |k| * (4 * Med.Nbar Q + 2 * Med.Hbar μ Q)) :=
      mul_le_mul hSg' (mul_le_mul hPS hsum (by positivity) (by positivity)) (by positivity)
        (by positivity)
    calc _ ≤ (2 * Med.H1bar μ Q / |k|) / alP μ Q ^ 2 +
          Q / Real.sqrt μ * (2 * Med.Hbar μ Q / |k| * (4 * Med.Nbar Q + 2 * Med.Hbar μ Q)) /
            (alP μ Q ^ 2 * (2 * Real.sqrt μ) ^ 2) :=
          add_le_add (div_le_div_of_nonneg_right hPS' (by positivity))
            (div_le_div_of_nonneg_right num (by positivity))
      _ = c2 / |k| := by rw [hc2]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := abs_nonneg (hd1 M M' x)
  have a2 := abs_nonneg (hd M M' x)
  have m1 := mul_le_mul_of_nonneg_left f1 a1
  have m2 := mul_le_mul_of_nonneg_left f2 a2
  have hCr : Crho μ Q = c1 + c2 := by rw [hc1, hc2]; rfl
  rw [hCr]
  have ee : (c1 + c2) * (|hd1 M M' x| + |hd M M' x|) / |k| =
      |hd1 M M' x| * (c1 / |k|) + |hd M M' x| * (c2 / |k|) + (c1 * |hd M M' x| + c2 * |hd1 M M' x|) / |k| := by
    field_simp; ring
  rw [ee]
  have : 0 ≤ (c1 * |hd M M' x| + c2 * |hd1 M M' x|) / |k| :=
    div_nonneg (add_nonneg (mul_nonneg hc1n a2) (mul_nonneg hc2n a1)) hkp.le
  linarith

end PaperVerify.RLM
