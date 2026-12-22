import PaperVerify.RLMRemMid
import PaperVerify.RLMIdent

/-! # thm:rem — the physical identity (lem:ident) and the pointwise splitting -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)

variable (M M') in
/-- the second-order remainder `R(k) = F(q̃)(k) - F(q)(k) - DF(q)h(k)` -/
noncomputable def Rem (k : ℝ) : ℂ := Fdat M'.q k - Fdat M.q k - DF M.q (hd M M') k

include hZ hZ'

/-- **lem:ident** in physical variables -/
theorem ident_phys {k : ℝ} (hk : k ≠ 0) :
    Rem M M' k = udiff M.q M'.q k 0 ^ 2 / PP M M' k 0
      + I * k * (∫ x in (0:ℝ)..1, (1 - 4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x)
      - 2 * ∫ x in (0:ℝ)..1, udiff M.q M'.q k x ^ 2 *
          (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) * Ef M.q k x / PP M M' k x ^ 2 := by
  have hPu : ∀ x, PP M M' k x = udiff M.q M'.q k x + 2 * imp M.q k x := fun x => by
    simp only [PP, udiff]; ring
  have hre := rexact hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk
  have hid := ident (κ := I * k) (p := imp M.q k) (u := udiff M.q M'.q k)
    (h := fun x => (hd M M' x : ℂ)) (E := Ef M.q k)
    (p' := fun x => I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2)
    (fun x _ => hasDerivAt_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x)
    ((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.comp M.qc))).sub
      (continuous_const.mul ((continuous_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk).pow 2))).continuousOn
    (Complex.continuous_ofReal.comp (continuous_hd M M')).continuousOn
    (fun x _ => hasDerivAt_Ef M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x)
    (Ef_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk)
    (fun x _ => by
      have := hasDerivAt_udiff hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk x
      simpa [hd] using this)
    (by simp [udiff, imp_one M.hμ0 M.hd M.hc1 M.h0 M.hμ hk, imp_one M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk])
    (fun x hx => by rw [← hPu]; exact PP_ne hZ hZ' hk hx)
  unfold Rem
  rw [show DF M.q (hd M M') k = DF M.q (fun t => M'.q t - M.q t) k from rfl, hre, hid]
  simp only [← hPu]

omit hZ hZ' in
/-- Fubini for a bounded nonnegative jointly measurable `F` on `(1,K] × (0,1]` -/
lemma fubini_bound {K B G : ℝ} {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (h0 : ∀ k t, 0 ≤ F k t) (hB : ∀ k ∈ Ioc 1 K, ∀ t ∈ Ioc (0:ℝ) 1, F k t ≤ B)
    (hG : ∀ t ∈ Ioc (0:ℝ) 1, ∫ k in Ioc 1 K, F k t ≤ G) :
    IntegrableOn (fun k => ∫ t in Ioc (0:ℝ) 1, F k t) (Ioc 1 K) ∧
      ∫ k in Ioc 1 K, ∫ t in Ioc (0:ℝ) 1, F k t ≤ G := by
  set μ1 := volume.restrict (Ioc (1:ℝ) K)
  set μ2 := volume.restrict (Ioc (0:ℝ) 1)
  haveI : IsFiniteMeasure μ1 := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  haveI : IsFiniteMeasure μ2 := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint : Integrable (Function.uncurry F) (μ1.prod μ2) := by
    refine Integrable.of_bound hF.aestronglyMeasurable B ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs]
    show |F p.1 p.2| ≤ B
    rw [abs_of_nonneg (h0 _ _)]
    exact hB p.1 hp.1 p.2 hp.2
  refine ⟨hint.integral_prod_left, ?_⟩
  have hsw := integral_integral_swap hint
  simp only [μ1, μ2] at hsw
  rw [hsw]
  have hG0 : 0 ≤ G := by
    have h1 := hG 1 ⟨one_pos, le_rfl⟩
    exact le_trans (setIntegral_nonneg measurableSet_Ioc fun k _ => h0 k 1) h1
  calc ∫ t in Ioc (0:ℝ) 1, ∫ k in Ioc 1 K, F k t ≤ ∫ t in Ioc (0:ℝ) 1, G :=
        setIntegral_mono_on hint.integral_prod_right (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hG
    _ = G := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp

/-- `|u(x)| ≤ |k| E |∫_x^1 h φφ̃|` -/
lemma udiff_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖udiff M.q M'.q k x‖ ≤
      |k| * Med.Ebar μ Q * ‖∫ s in Ioo x 1, (hd M M' s : ℂ) * jj M M' k s‖ := by
  have hrep := udiff_repr hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk x
  have hj := jj_norm_ge hZ hZ' hk hx
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hjp : 0 < ‖jj M M' k x‖ := lt_of_lt_of_le (by positivity) hj
  have h1 : ‖jj M M' k x‖ * ‖udiff M.q M'.q k x‖ =
      |k| * ‖∫ s in Ioo x 1, (hd M M' s : ℂ) * jj M M' k s‖ := by
    rw [← norm_mul, show jj M M' k x * udiff M.q M'.q k x = _ from hrep, ← integral_Ioo_eq hx.2]
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rfl
  rw [← mul_le_mul_iff_of_pos_left hjp, h1]
  have := norm_nonneg (∫ s in Ioo x 1, (hd M M' s : ℂ) * jj M M' k s)
  calc |k| * ‖∫ s in Ioo x 1, (hd M M' s : ℂ) * jj M M' k s‖
      = (1 / Med.Ebar μ Q) * (|k| * Med.Ebar μ Q * ‖∫ s in Ioo x 1, (hd M M' s : ℂ) * jj M M' k s‖) := by
        field_simp
    _ ≤ _ := by gcongr

omit hZ' in
/-- `|DF(q) f| ≤ |k| E |∫_0^1 f φ₊²|` -/
lemma DF_le {f : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0) :
    ‖DF M.q f k‖ ≤ |k| * Med.Ebar μ Q * ‖∫ s in Ioo 0 1, (f s : ℂ) * jj M M k s‖ := by
  have hj := jj_norm_ge hZ hZ hk (x := 0) ⟨le_rfl, zero_le_one⟩
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hj0 := jj_ne (M := M) (M' := M) hk 0
  have e : DF M.q f k = -(I * k) / jj M M k 0 * ∫ s in Ioo 0 1, (f s : ℂ) * jj M M k s := by
    rw [DF, ← integral_Ioo_eq zero_le_one, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; funext s
    simp only [Ef, jj] at hj0 ⊢
    field_simp
  rw [e, norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hjp : 0 < ‖jj M M k 0‖ := lt_of_lt_of_le (by positivity) hj
  have h1 : |k| / ‖jj M M k 0‖ ≤ |k| * Med.Ebar μ Q := by
    rw [div_le_iff₀ hjp]
    calc |k| = |k| * Med.Ebar μ Q * (1 / Med.Ebar μ Q) := by field_simp
      _ ≤ _ := by gcongr
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

omit hZ' in
/-- `|𝓔| ≤ E²/μ` -/
lemma Ef_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖Ef M.q k x‖ ≤ Med.Ebar μ Q ^ 2 / μ :=
  norm_Ef_le (M.withMu hZ).hμ0 (M.withMu hZ).hd (M.withMu hZ).hc1 (M.withMu hZ).h0
    (M.withMu hZ).hμ hZ.withMu.B_le hk hx

omit hZ' in
/-- `|p'| ≤ Q/(2√μ) + H₁` for `|k| ≥ 1` -/
lemma imp_deriv_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2‖ ≤ Q / (2 * Real.sqrt μ) + Med.H1bar μ Q := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have h1 := M.imp_deriv_sub_le hZ hk0 hx
  have h2 := nu'_le hZ hx
  have hH := H1bar_nonneg hZ
  calc _ = ‖((I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) - nu' M.q M.q1 x) +
        (nu' M.q M.q1 x : ℂ)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ Med.H1bar μ Q + Q / (2 * Real.sqrt μ) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := h1.trans (div_le_self hH hk)
        linarith
    _ = _ := by ring

omit hZ hZ' in
/-- `Re P > 0` everywhere (flux identity), so `P ≠ 0` on all of `ℝ` -/
lemma PP_ne_all {k : ℝ} (hk : k ≠ 0) (x : ℝ) : PP M M' k x ≠ 0 := by
  intro h
  have h1 := M.imp_re hk x
  have h2 := M'.imp_re hk x
  have hφ := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
  have hφ' := jost_ne_zero M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk x
  have : (PP M M' k x).re = 1 / ‖jost M.q k x‖ ^ 2 + 1 / ‖jost M'.q k x‖ ^ 2 := by
    simp only [PP, Complex.add_re, h1, h2]
  rw [h, Complex.zero_re] at this
  have a : 0 < 1 / ‖jost M.q k x‖ ^ 2 := by have := norm_pos_iff.2 hφ; positivity
  have b : 0 < 1 / ‖jost M'.q k x‖ ^ 2 := by have := norm_pos_iff.2 hφ'; positivity
  linarith

omit hZ hZ' in
lemma continuous_dHP {k : ℝ} (hk : k ≠ 0) : Continuous (dHP M M' k) := by
  have h1 : Continuous fun s => (hd1 M M' s : ℂ) := Complex.continuous_ofReal.comp (continuous_hd1 M M')
  have h2 : Continuous fun s => (hd M M' s : ℂ) := Complex.continuous_ofReal.comp (continuous_hd M M')
  have hP := continuous_PP M M' hk
  have hP' := continuous_PP' M M' hk
  exact ((h1.mul hP).sub (h2.mul hP')).div (hP.pow 2) fun s => pow_ne_zero 2 (PP_ne_all hk s)

omit hZ hZ' in
lemma continuous_uw {k : ℝ} (hk : k ≠ 0) : Continuous (uw M M' k) := by
  have hc : Continuous fun x => ∫ s in x..1, dHP M M' k s * jj M M' k s :=
    continuous_param_integral_x (F := fun _ s => dHP M M' k s * jj M M' k s)
      (fun _ => (continuous_dHP hk).mul (continuous_jj M M' k)) k
  exact hc.div (continuous_jj M M' k) fun x => jj_ne hk x

omit hZ hZ' in
lemma continuous_udiff {k : ℝ} (hk : k ≠ 0) : Continuous (udiff M.q M'.q k) :=
  (continuous_imp M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk).sub (continuous_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk)

omit hZ hZ' in
/-- Cauchy–Schwarz on a set: `(∫ab)² ≤ ∫a² ∫b²` -/
lemma cs_setIntegral {S : Set ℝ} {a b : ℝ → ℝ} (ha : IntegrableOn (fun x => a x ^ 2) S)
    (hb : IntegrableOn (fun x => b x ^ 2) S) (hab : IntegrableOn (fun x => a x * b x) S) :
    (∫ x in S, a x * b x) ^ 2 ≤ (∫ x in S, a x ^ 2) * ∫ x in S, b x ^ 2 := by
  set A := ∫ x in S, a x ^ 2
  set B := ∫ x in S, b x ^ 2
  set X := ∫ x in S, a x * b x
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * X + B := by
    intro t
    have hi : IntegrableOn (fun x => t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2) S :=
      ((ha.const_mul _).sub (hab.const_mul _)).add hb
    have h0 : 0 ≤ ∫ x in S, (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2) :=
      integral_nonneg fun x => by
        show (0:ℝ) ≤ t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2
        have := sq_nonneg (t * a x - b x)
        nlinarith
    have i1 : IntegrableOn (fun x => t ^ 2 * a x ^ 2) S := ha.const_mul _
    have i2 : IntegrableOn (fun x => 2 * t * (a x * b x)) S := hab.const_mul _
    have e1 : ∫ x in S, (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2) =
        (∫ x in S, (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x))) + ∫ x in S, b x ^ 2 :=
      integral_add (f := fun x => t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) (g := fun x => b x ^ 2)
        (i1.sub i2) hb
    have e2 : ∫ x in S, (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) =
        (∫ x in S, t ^ 2 * a x ^ 2) - ∫ x in S, 2 * t * (a x * b x) :=
      integral_sub (f := fun x => t ^ 2 * a x ^ 2) (g := fun x => 2 * t * (a x * b x)) i1 i2
    have e3 : ∫ x in S, t ^ 2 * a x ^ 2 = t ^ 2 * A := MeasureTheory.integral_const_mul _ _
    have e4 : ∫ x in S, 2 * t * (a x * b x) = 2 * t * X := MeasureTheory.integral_const_mul _ _
    rw [e1, e2, e3, e4] at h0
    linarith
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases hA.lt_or_eq with hA | hA
  · have := hq (X / A)
    have e : (X / A) ^ 2 * A - 2 * (X / A) * X + B = B - X ^ 2 / A := by field_simp; ring
    rw [e] at this
    have : X ^ 2 / A ≤ B := by linarith
    rwa [div_le_iff₀ hA, mul_comm] at this
  · rw [← hA, zero_mul]
    by_contra hX
    push Not at hX
    have hX0 : X ≠ 0 := fun h => by rw [h] at hX; simp at hX
    have := hq ((B + 1) / (2 * X))
    rw [← hA] at this
    have e : ((B + 1) / (2 * X)) ^ 2 * 0 - 2 * ((B + 1) / (2 * X)) * X + B = -1 := by
      field_simp; ring
    linarith

variable (M M') in
/-- the `k`-independent main part `f = (1 - 4ν²/(ν+ν̃)²) h` -/
noncomputable def fmain (s : ℝ) : ℝ := (1 - 4 * nu M.q s ^ 2 / Sg M M' s ^ 2) * hd M M' s

omit hZ hZ' in
lemma continuous_Ef {k : ℝ} : Continuous (Ef M.q k) := by
  unfold Ef
  exact ((continuous_jost M.qc M.h0).div_const _).pow 2

lemma continuous_fmain : Continuous (fmain M M') := by
  have hS : Continuous (Sg M M') := (continuous_nu_M hZ).add (continuous_nu_M hZ')
  unfold fmain
  exact (continuous_const.sub ((continuous_const.mul ((continuous_nu_M hZ).pow 2)).div (hS.pow 2)
    fun s => pow_ne_zero 2 (by have := Sg_ge hZ hZ' s; have := Real.sqrt_pos.2 hZ.hμ; linarith))).mul
    (continuous_hd M M')

/-- **the splitting** `R = u(0)²/P(0) - DF(q)f + ik ∫(4ν²/Σ² - 4p²/P²) h 𝓔 - 2∫u²p'𝓔/P²` -/
theorem rem_split {k : ℝ} (hk : k ≠ 0) :
    Rem M M' k = udiff M.q M'.q k 0 ^ 2 / PP M M' k 0 - DF M.q (fmain M M') k
      + I * k * (∫ x in (0:ℝ)..1, (4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2 -
          4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x)
      - 2 * ∫ x in (0:ℝ)..1, udiff M.q M'.q k x ^ 2 *
          (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) * Ef M.q k x / PP M M' k x ^ 2 := by
  rw [ident_phys hZ hZ' hk]
  have hS : Continuous (Sg M M') := (continuous_nu_M hZ).add (continuous_nu_M hZ')
  have hSc : Continuous fun x => (Sg M M' x : ℂ) := Complex.continuous_ofReal.comp hS
  have hS0 : ∀ x, (Sg M M' x : ℂ) ≠ 0 := fun x => by
    have := Sg_ge hZ hZ' x; have := Real.sqrt_pos.2 hZ.hμ
    exact_mod_cast (show Sg M M' x ≠ 0 by linarith)
  have hν : Continuous fun x => (nu M.q x : ℂ) := Complex.continuous_ofReal.comp (continuous_nu_M hZ)
  have hh : Continuous fun x => (hd M M' x : ℂ) := Complex.continuous_ofReal.comp (continuous_hd M M')
  have hE := continuous_Ef (M := M) (k := k)
  have hp := continuous_imp M.hμ0 M.hd M.hc1 M.h0 M.hμ hk
  have hP := continuous_PP M M' hk
  have c1 : Continuous fun x => (1 - 4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2) * (hd M M' x : ℂ) * Ef M.q k x :=
    ((continuous_const.sub ((continuous_const.mul (hν.pow 2)).div (hSc.pow 2)
      fun x => pow_ne_zero 2 (hS0 x))).mul hh).mul hE
  have c2 : Continuous fun x => (4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2 -
      4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x :=
    ((((continuous_const.mul (hν.pow 2)).div (hSc.pow 2) fun x => pow_ne_zero 2 (hS0 x)).sub
      ((continuous_const.mul (hp.pow 2)).div (hP.pow 2) fun x => pow_ne_zero 2 (PP_ne_all hk x))).mul
      hh).mul hE
  have hsplit : ∫ x in (0:ℝ)..1, (1 - 4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x =
      (∫ x in (0:ℝ)..1, (1 - 4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2) * (hd M M' x : ℂ) * Ef M.q k x) +
      ∫ x in (0:ℝ)..1, (4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2 -
          4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x := by
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hDF : DF M.q (fmain M M') k = -(I * k) *
      ∫ x in (0:ℝ)..1, (1 - 4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2) * (hd M M' x : ℂ) * Ef M.q k x := by
    rw [DF]
    refine congrArg (fun z => -(I * (k:ℂ)) * z) ?_
    exact intervalIntegral.integral_congr fun x _ => by simp only [fmain]; push_cast; ring
  rw [hsplit, hDF]
  ring

/-- `|u(0)²/P(0)| ≤ |k| E (C_u N₁/α) |∫ h φφ̃|` -/
lemma bound_A {k : ℝ} (hk : 1 ≤ |k|) :
    ‖udiff M.q M'.q k 0 ^ 2 / PP M M' k 0‖ ≤
      |k| * Med.Ebar μ Q * (Cu μ Q * N1 M M' / alP μ Q) *
        ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hα := alP_pos hZ hZ'
  have hP : alP μ Q ≤ ‖PP M M' k 0‖ := PP_norm_ge hZ hZ' hk0 h0
  have hu1 := udiff_le hZ hZ' hk0 h0
  have hu2 := u_norm_le hZ hZ' hk h0
  have hCN : 0 ≤ Cu μ Q * N1 M M' := mul_nonneg (Cu_nonneg hZ hZ') N1_nonneg
  rw [norm_div, norm_pow, sq, div_le_iff₀ (lt_of_lt_of_le hα hP)]
  calc ‖udiff M.q M'.q k 0‖ * ‖udiff M.q M'.q k 0‖
      ≤ (|k| * Med.Ebar μ Q * ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖) * (Cu μ Q * N1 M M') :=
        mul_le_mul hu1 hu2 (norm_nonneg _)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (by unfold Med.Ebar; positivity)) (norm_nonneg _))
    _ = |k| * Med.Ebar μ Q * (Cu μ Q * N1 M M' / alP μ Q) *
        ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ * alP μ Q := by field_simp
    _ ≤ _ := by
        have : 0 ≤ |k| * Med.Ebar μ Q * (Cu μ Q * N1 M M' / alP μ Q) *
            ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ := by
          have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
          exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hE.le) (div_nonneg hCN hα.le))
            (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hP this

/-- the middle-term error: `|∫(4ν²/Σ² - 4p²/P²) h 𝓔| ≤ (E²/μ) C (∫h²/|k| + ∫|u_w||h|)` -/
lemma bound_C {k : ℝ} (hk : 1 ≤ |k|) (hs1 : N1 M M' ≤ μ)
    (hs2 : Cu μ Q * N1 M M' ≤ μ / (2 * Med.Ebar μ Q)) :
    ‖∫ x in (0:ℝ)..1, (4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2 -
          4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x‖ ≤
      Med.Ebar μ Q ^ 2 / μ * Cmid μ Q * ((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) / |k| +
        ∫ x in Ioc (0:ℝ) 1, ‖uw M M' k x‖ * |hd M M' x|) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := by linarith
  have hρ : 0 ≤ Med.Ebar μ Q ^ 2 / μ := by have := hZ.hμ; positivity
  have hCm : 0 ≤ Cmid μ Q := by
    have := hZ.hμ; have := Hbar_nonneg hZ; have := Med.Nbar_pos hZ.hQ
    unfold Cmid Czeta Med.Ebar; positivity
  have hh2 : Continuous fun x => hd M M' x ^ 2 := (continuous_hd M M').pow 2
  have hw : Continuous fun x => ‖uw M M' k x‖ * |hd M M' x| :=
    (continuous_uw hk0).norm.mul (continuous_hd M M').abs
  have hg : IntervalIntegrable (fun x => Med.Ebar μ Q ^ 2 / μ * Cmid μ Q *
      (hd M M' x ^ 2 / |k| + ‖uw M M' k x‖ * |hd M M' x|)) volume 0 1 :=
    (continuous_const.mul ((hh2.div_const _).add hw)).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun x hx => ?_) hg).trans (le_of_eq ?_)
  · have hx' : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
    have h1 := mid_pt hZ hZ' hk hx' hs1 hs2
    have h2 := Ef_le hZ hk0 hx'
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_sub_rev] at h1
    calc _ ≤ Cmid μ Q * (|hd M M' x| / |k| + ‖uw M M' k x‖) * |hd M M' x| * (Med.Ebar μ Q ^ 2 / μ) := by
          gcongr
      _ = _ := by rw [← sq_abs (hd M M' x)]; field_simp
  · rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_const_mul,
      integral_add ((hh2.div_const _).integrableOn_Ioc) hw.integrableOn_Ioc, MeasureTheory.integral_div]

/-- the last term: `|2∫u²p'𝓔/P²| ≤ 2 C_p (E²/μ)/α² ∫|u|²` -/
lemma bound_D {k : ℝ} (hk : 1 ≤ |k|) :
    ‖2 * ∫ x in (0:ℝ)..1, udiff M.q M'.q k x ^ 2 *
          (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) * Ef M.q k x / PP M M' k x ^ 2‖ ≤
      2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 *
        ∫ x in Ioc (0:ℝ) 1, ‖udiff M.q M'.q k x‖ ^ 2 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hα := alP_pos hZ hZ'
  have hc : 0 ≤ (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 := by
    have := hZ.hμ; have := hZ.hQ; have := H1bar_nonneg hZ; positivity
  have hu : Continuous fun x => ‖udiff M.q M'.q k x‖ ^ 2 := (continuous_udiff hk0).norm.pow 2
  have hb : ‖∫ x in (0:ℝ)..1, udiff M.q M'.q k x ^ 2 *
          (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) * Ef M.q k x / PP M M' k x ^ 2‖ ≤
      ∫ x in (0:ℝ)..1, (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 *
        ‖udiff M.q M'.q k x‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun x hx => ?_) ((continuous_const.mul hu).intervalIntegrable _ _)
    have hx' : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
    have h1 := imp_deriv_le hZ hk hx'
    have h2 := Ef_le hZ hk0 hx'
    have hP : alP μ Q ≤ ‖PP M M' k x‖ := PP_norm_ge hZ hZ' hk0 hx'
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    rw [div_le_iff₀ (by have := lt_of_lt_of_le hα hP; positivity)]
    calc ‖udiff M.q M'.q k x‖ ^ 2 * ‖I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2‖ * ‖Ef M.q k x‖
        ≤ ‖udiff M.q M'.q k x‖ ^ 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) := by
          gcongr
          exact mul_nonneg (by positivity) (add_nonneg (div_nonneg hZ.hQ (by positivity)) (H1bar_nonneg hZ))
      _ = (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 *
            ‖udiff M.q M'.q k x‖ ^ 2 * alP μ Q ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  rw [norm_mul, show ‖(2:ℂ)‖ = 2 by simp]
  calc 2 * ‖_‖ ≤ 2 * ∫ x in (0:ℝ)..1, (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) /
        alP μ Q ^ 2 * ‖udiff M.q M'.q k x‖ ^ 2 := by gcongr
    _ = _ := by
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_const_mul]; ring

/-- **pointwise splitting bound** (small `N₁`, `k ≥ 1`) -/
theorem rem_pt_small {k : ℝ} (hk : 1 ≤ k) (hs1 : N1 M M' ≤ μ)
    (hs2 : Cu μ Q * N1 M M' ≤ μ / (2 * Med.Ebar μ Q)) :
    ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤ 4 * (
      (Med.Ebar μ Q * (Cu μ Q * N1 M M' / alP μ Q)) ^ 2 *
        ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 +
      Med.Ebar μ Q ^ 2 * ‖∫ s in Ioo 0 1, (fmain M M' s : ℂ) * jj M M k s‖ ^ 2 +
      2 * (Med.Ebar μ Q ^ 2 / μ * Cmid μ Q) ^ 2 * ((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) ^ 2 / k ^ 2 +
        (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) * ∫ x in Ioc (0:ℝ) 1, ‖uw M M' k x‖ ^ 2) +
      (2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 *
        (Cu μ Q * N1 M M')) ^ 2 * Med.Ebar μ Q ^ 2 *
        ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2) := by
  have hk1 : 1 ≤ |k| := by rwa [abs_of_pos (by linarith)]
  have hk0 : k ≠ 0 := by linarith
  have hkp : 0 < k := by linarith
  have habs : |k| = k := abs_of_pos hkp
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  set E := Med.Ebar μ Q
  set L2 := ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2
  have hL2 : 0 ≤ L2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  -- the four pieces
  set A := udiff M.q M'.q k 0 ^ 2 / PP M M' k 0
  set Cint := ∫ x in (0:ℝ)..1, (4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2 -
          4 * imp M.q k x ^ 2 / PP M M' k x ^ 2) * (hd M M' x : ℂ) * Ef M.q k x
  set D := 2 * ∫ x in (0:ℝ)..1, udiff M.q M'.q k x ^ 2 *
          (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) * Ef M.q k x / PP M M' k x ^ 2
  have hsplit := rem_split hZ hZ' hk0
  have hR : ‖Rem M M' k‖ / k ≤ ‖A‖ / k + ‖DF M.q (fmain M M') k‖ / k + ‖Cint‖ + ‖D‖ / k := by
    rw [hsplit]
    have : ‖A - DF M.q (fmain M M') k + I * k * Cint - D‖ ≤
        ‖A‖ + ‖DF M.q (fmain M M') k‖ + k * ‖Cint‖ + ‖D‖ := by
      have e : ‖I * (k:ℂ) * Cint‖ = k * ‖Cint‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      calc _ ≤ ‖A - DF M.q (fmain M M') k + I * k * Cint‖ + ‖D‖ := norm_sub_le _ _
        _ ≤ ‖A - DF M.q (fmain M M') k‖ + ‖I * (k:ℂ) * Cint‖ + ‖D‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖A‖ + ‖DF M.q (fmain M M') k‖ + ‖I * (k:ℂ) * Cint‖ + ‖D‖ := by gcongr; exact norm_sub_le _ _
        _ = _ := by rw [e]
    calc ‖A - DF M.q (fmain M M') k + I * k * Cint - D‖ / k
        ≤ (‖A‖ + ‖DF M.q (fmain M M') k‖ + k * ‖Cint‖ + ‖D‖) / k := by gcongr
      _ = _ := by field_simp
  -- bounds of the pieces
  have b1 : ‖A‖ / k ≤ E * (Cu μ Q * N1 M M' / alP μ Q) *
      ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ := by
    rw [div_le_iff₀ hkp]
    have := bound_A hZ hZ' hk1
    rw [habs] at this
    linarith
  have b2 : ‖DF M.q (fmain M M') k‖ / k ≤ E * ‖∫ s in Ioo 0 1, (fmain M M' s : ℂ) * jj M M k s‖ := by
    rw [div_le_iff₀ hkp]
    have := DF_le hZ (f := fmain M M') hk0
    rw [habs] at this
    linarith
  set W := ∫ x in Ioc (0:ℝ) 1, ‖uw M M' k x‖ * |hd M M' x|
  set Uw := ∫ x in Ioc (0:ℝ) 1, ‖uw M M' k x‖ ^ 2
  have b3 : ‖Cint‖ ≤ E ^ 2 / μ * Cmid μ Q * (L2 / k + W) := by
    have := bound_C hZ hZ' hk1 hs1 hs2
    rwa [habs] at this
  have hW : W ^ 2 ≤ Uw * L2 := by
    have hc1 : Continuous fun x => ‖uw M M' k x‖ := (continuous_uw hk0).norm
    have hc2 : Continuous fun x => |hd M M' x| := (continuous_hd M M').abs
    have := cs_setIntegral (S := Ioc (0:ℝ) 1) (a := fun x => ‖uw M M' k x‖) (b := fun x => |hd M M' x|)
      (hc1.pow 2).integrableOn_Ioc (hc2.pow 2).integrableOn_Ioc (hc1.mul hc2).integrableOn_Ioc
    simp only [sq_abs] at this
    exact this
  set U := ∫ x in Ioc (0:ℝ) 1, ‖udiff M.q M'.q k x‖ ^ 2
  set cD := 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (E ^ 2 / μ) / alP μ Q ^ 2
  have hcD : 0 ≤ cD := by
    have := hZ.hμ; have := hZ.hQ; have := H1bar_nonneg hZ; have := alP_pos hZ hZ'; positivity
  have b4 : ‖D‖ / k ≤ cD * U / k := by
    gcongr
    exact bound_D hZ hZ' hk1
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Ioc fun x _ => by positivity
  have hUb : U ≤ (Cu μ Q * N1 M M') ^ 2 := by
    calc U ≤ ∫ x in Ioc (0:ℝ) 1, (Cu μ Q * N1 M M') ^ 2 :=
          setIntegral_mono_on ((continuous_udiff hk0).norm.pow 2).integrableOn_Ioc
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx =>
            pow_le_pow_left₀ (norm_nonneg _) (u_norm_le hZ hZ' hk1 (Ioc_subset_Icc_self hx)) 2
      _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp
  have hSt : Continuous fun t => ‖∫ s in t..1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 :=
    ((continuous_param_integral_x (F := fun _ s => (hd M M' s : ℂ) * jj M M' k s)
      (fun _ => (Complex.continuous_ofReal.comp (continuous_hd M M')).mul (continuous_jj M M' k)) k).norm).pow 2
  have hUk : U ≤ k ^ 2 * E ^ 2 * ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 := by
    have hi : IntegrableOn (fun t => ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2) (Ioc 0 1) := by
      refine hSt.integrableOn_Ioc.congr_fun (fun t ht => ?_) measurableSet_Ioc
      simp only [integral_Ioo_eq ht.2]
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on ((continuous_udiff hk0).norm.pow 2).integrableOn_Ioc
      (hi.const_mul _) measurableSet_Ioc fun t ht => ?_
    have := udiff_le hZ hZ' hk0 (Ioc_subset_Icc_self ht)
    rw [habs] at this
    calc ‖udiff M.q M'.q k t‖ ^ 2 ≤ (k * E * ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by ring
  -- combine
  have hx1 : 0 ≤ ‖A‖ / k := by positivity
  have hx2 : 0 ≤ ‖DF M.q (fmain M M') k‖ / k := by positivity
  have hx4 : 0 ≤ ‖D‖ / k := by positivity
  have hsq := PaperVerify.PlanchVar.sq_sum4_le (‖A‖ / k) (‖DF M.q (fmain M M') k‖ / k) ‖Cint‖ (‖D‖ / k)
  have hRk : (‖Rem M M' k‖ / k) ^ 2 ≤ (‖A‖ / k + ‖DF M.q (fmain M M') k‖ / k + ‖Cint‖ + ‖D‖ / k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hR 2
  have s1 : (‖A‖ / k) ^ 2 ≤ (E * (Cu μ Q * N1 M M' / alP μ Q)) ^ 2 *
      ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hx1 b1 2
  have s2 : (‖DF M.q (fmain M M') k‖ / k) ^ 2 ≤ E ^ 2 * ‖∫ s in Ioo 0 1, (fmain M M' s : ℂ) * jj M M k s‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hx2 b2 2
  have hρC : 0 ≤ E ^ 2 / μ * Cmid μ Q := by
    have := hZ.hμ; have := Hbar_nonneg hZ; have := Med.Nbar_pos hZ.hQ
    have : 0 ≤ Cmid μ Q := by unfold Cmid Czeta Med.Ebar; positivity
    positivity
  have hW0 : 0 ≤ W := setIntegral_nonneg measurableSet_Ioc fun x _ => by positivity
  have s3 : ‖Cint‖ ^ 2 ≤ 2 * (E ^ 2 / μ * Cmid μ Q) ^ 2 * (L2 ^ 2 / k ^ 2 + L2 * Uw) := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) b3 2
    have : (L2 / k + W) ^ 2 ≤ 2 * (L2 ^ 2 / k ^ 2 + L2 * Uw) := by
      have : (L2 / k + W) ^ 2 ≤ 2 * ((L2 / k) ^ 2 + W ^ 2) := by nlinarith [sq_nonneg (L2 / k - W)]
      rw [div_pow] at this; nlinarith
    calc ‖Cint‖ ^ 2 ≤ (E ^ 2 / μ * Cmid μ Q * (L2 / k + W)) ^ 2 := h3
      _ = (E ^ 2 / μ * Cmid μ Q) ^ 2 * (L2 / k + W) ^ 2 := by ring
      _ ≤ (E ^ 2 / μ * Cmid μ Q) ^ 2 * (2 * (L2 ^ 2 / k ^ 2 + L2 * Uw)) := by gcongr
      _ = _ := by ring
  have s4 : (‖D‖ / k) ^ 2 ≤ (cD * (Cu μ Q * N1 M M')) ^ 2 * E ^ 2 *
      ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 := by
    have h4 := pow_le_pow_left₀ hx4 b4 2
    refine h4.trans ?_
    have hUU : U ^ 2 ≤ (Cu μ Q * N1 M M') ^ 2 * U := by rw [sq]; exact mul_le_mul_of_nonneg_right hUb hU0
    calc (cD * U / k) ^ 2 = cD ^ 2 * U ^ 2 / k ^ 2 := by ring
      _ ≤ cD ^ 2 * ((Cu μ Q * N1 M M') ^ 2 * U) / k ^ 2 := by gcongr
      _ ≤ cD ^ 2 * ((Cu μ Q * N1 M M') ^ 2 * (k ^ 2 * E ^ 2 *
            ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2)) / k ^ 2 := by gcongr
      _ = _ := by field_simp
  rw [div_pow] at hRk
  calc ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤ _ := hRk
    _ ≤ _ := hsq
    _ ≤ _ := by gcongr

end PaperVerify.RLM
