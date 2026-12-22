import PaperVerify.RLMRemMain
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # the data norm `‖a‖_{Y_K}² = ∫_0^K ω(k)|a(k)|² dk`, `ω = min(1, k⁻²)`

`Yn K a` is the `Y_K` norm of a function `a : ℝ → ℂ`; `YAdm K a` says that `a` is measurable
and `ω|a|²` is integrable on `(0,K]`.  Triangle inequality on admissible functions, the bound
`∫_1^K |a|²/k² ≤ ‖a‖²_{Y_K}`, and `‖a‖_{Y_K} ≤ √2 δ` if `|a| ≤ δ` (eq:noise). -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

noncomputable def Ysq (K : ℝ) (a : ℝ → ℂ) : ℝ := ∫ k in Ioc 0 K, omg k * ‖a k‖ ^ 2
noncomputable def Yn (K : ℝ) (a : ℝ → ℂ) : ℝ := Real.sqrt (Ysq K a)

structure YAdm (K : ℝ) (a : ℝ → ℂ) : Prop where
  meas : Measurable a
  int : IntegrableOn (fun k => omg k * ‖a k‖ ^ 2) (Ioc 0 K)

variable {K : ℝ} {a b : ℝ → ℂ}

lemma Ysq_nonneg (K : ℝ) (a : ℝ → ℂ) : 0 ≤ Ysq K a :=
  integral_nonneg fun k => mul_nonneg (omg_bounds k).1 (sq_nonneg _)

lemma Yn_nonneg (K : ℝ) (a : ℝ → ℂ) : 0 ≤ Yn K a := Real.sqrt_nonneg _

lemma Yn_sq (K : ℝ) (a : ℝ → ℂ) : Yn K a ^ 2 = Ysq K a := Real.sq_sqrt (Ysq_nonneg K a)

lemma YAdm.of_bound {C : ℝ} (hm : Measurable a) (hb : ∀ k ∈ Ioc 0 K, ‖a k‖ ≤ C) : YAdm K a := by
  refine ⟨hm, IntegrableOn.of_bound measure_Ioc_lt_top
    ((omg_meas.mul (hm.norm.pow_const 2)).aestronglyMeasurable) (C ^ 2) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (omg_bounds k).1 (sq_nonneg _))]
  calc omg k * ‖a k‖ ^ 2 ≤ 1 * C ^ 2 :=
        mul_le_mul (omg_bounds k).2 (pow_le_pow_left₀ (norm_nonneg _) (hb k hk) 2) (sq_nonneg _)
          zero_le_one
    _ = C ^ 2 := one_mul _

lemma Ysq_neg (K : ℝ) (a : ℝ → ℂ) : Ysq K (fun k => -a k) = Ysq K a := by
  simp only [Ysq, norm_neg]

lemma YAdm.neg (h : YAdm K a) : YAdm K (fun k => -a k) :=
  ⟨h.meas.neg, by simpa only [norm_neg] using h.int⟩

lemma YAdm.add (ha : YAdm K a) (hb : YAdm K b) : YAdm K (fun k => a k + b k) := by
  refine ⟨ha.meas.add hb.meas, ?_⟩
  refine Integrable.mono' ((ha.int.const_mul 2).add (hb.int.const_mul 2))
    ((omg_meas.mul ((ha.meas.add hb.meas).norm.pow_const 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k => ?_)
  have h0 := (omg_bounds k).1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  have h2 : ‖a k + b k‖ ^ 2 ≤ (‖a k‖ + ‖b k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h1 : ‖a k + b k‖ ^ 2 ≤ 2 * ‖a k‖ ^ 2 + 2 * ‖b k‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)]
  show omg k * ‖a k + b k‖ ^ 2 ≤ 2 * (omg k * ‖a k‖ ^ 2) + 2 * (omg k * ‖b k‖ ^ 2)
  nlinarith

lemma YAdm.sub (ha : YAdm K a) (hb : YAdm K b) : YAdm K (fun k => a k - b k) := by
  have := ha.add hb.neg
  simpa only [← sub_eq_add_neg] using this

lemma Ysq_add_le (ha : YAdm K a) (hb : YAdm K b) :
    Ysq K (fun k => a k + b k) ≤ (Yn K a + Yn K b) ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun k => Real.sqrt (omg k) * ‖a k‖ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun k => Real.sqrt (omg k) * ‖b k‖ := ⟨_, rfl⟩
  have hu2 : ∀ k, u k ^ 2 = omg k * ‖a k‖ ^ 2 := fun k => by
    rw [hu]; show (Real.sqrt (omg k) * ‖a k‖) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (omg_bounds k).1]
  have hv2 : ∀ k, v k ^ 2 = omg k * ‖b k‖ ^ 2 := fun k => by
    rw [hv]; show (Real.sqrt (omg k) * ‖b k‖) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (omg_bounds k).1]
  have iu : IntegrableOn (fun k => u k ^ 2) (Ioc 0 K) := by simpa only [hu2] using ha.int
  have iv : IntegrableOn (fun k => v k ^ 2) (Ioc 0 K) := by simpa only [hv2] using hb.int
  have hum : Measurable u := by rw [hu]; exact omg_meas.sqrt.mul ha.meas.norm
  have hvm : Measurable v := by rw [hv]; exact omg_meas.sqrt.mul hb.meas.norm
  have iuv : IntegrableOn (fun k => u k * v k) (Ioc 0 K) := by
    refine Integrable.mono' (iu.add iv) (hum.mul hvm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    rw [Real.norm_eq_abs]
    show |u k * v k| ≤ u k ^ 2 + v k ^ 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u k - v k), sq_nonneg (u k + v k)]
  have hcs := cs_setIntegral iu iv iuv
  have eA : ∫ k in Ioc 0 K, u k ^ 2 = Ysq K a := by simp only [hu2]; rfl
  have eB : ∫ k in Ioc 0 K, v k ^ 2 = Ysq K b := by simp only [hv2]; rfl
  rw [eA, eB] at hcs
  have hX : ∫ k in Ioc 0 K, u k * v k ≤ Yn K a * Yn K b := by
    have h := Real.abs_le_sqrt hcs
    rw [Real.sqrt_mul (Ysq_nonneg K a)] at h
    exact (le_abs_self _).trans h
  have hpt : ∀ k, omg k * ‖a k + b k‖ ^ 2 ≤ u k ^ 2 + 2 * (u k * v k) + v k ^ 2 := by
    intro k
    have h0 := (omg_bounds k).1
    have h1 : ‖a k + b k‖ ^ 2 ≤ (‖a k‖ + ‖b k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have e1 : u k + v k = Real.sqrt (omg k) * (‖a k‖ + ‖b k‖) := by rw [hu, hv]; ring
    have e : u k ^ 2 + 2 * (u k * v k) + v k ^ 2 = omg k * (‖a k‖ + ‖b k‖) ^ 2 := by
      rw [show u k ^ 2 + 2 * (u k * v k) + v k ^ 2 = (u k + v k) ^ 2 by ring, e1, mul_pow,
        Real.sq_sqrt h0]
    rw [e]; exact mul_le_mul_of_nonneg_left h1 h0
  have i2 : IntegrableOn (fun k => 2 * (u k * v k)) (Ioc 0 K) := iuv.const_mul 2
  have i12 : IntegrableOn (fun k => u k ^ 2 + 2 * (u k * v k)) (Ioc 0 K) := iu.add i2
  have i123 : IntegrableOn (fun k => u k ^ 2 + 2 * (u k * v k) + v k ^ 2) (Ioc 0 K) :=
    i12.add iv
  calc Ysq K (fun k => a k + b k)
      ≤ ∫ k in Ioc 0 K, (u k ^ 2 + 2 * (u k * v k) + v k ^ 2) :=
        integral_mono (ha.add hb).int i123 hpt
    _ = Ysq K a + 2 * (∫ k in Ioc 0 K, u k * v k) + Ysq K b := by
        rw [integral_add i12 iv, integral_add iu i2, integral_const_mul, eA, eB]
    _ ≤ (Yn K a + Yn K b) ^ 2 := by
        have := Yn_sq K a
        have := Yn_sq K b
        nlinarith

/-- triangle inequality in `Y_K` -/
theorem Yn_add_le (ha : YAdm K a) (hb : YAdm K b) :
    Yn K (fun k => a k + b k) ≤ Yn K a + Yn K b := by
  have h := Real.sqrt_le_sqrt (Ysq_add_le ha hb)
  rwa [Real.sqrt_sq (add_nonneg (Yn_nonneg K a) (Yn_nonneg K b))] at h

theorem Yn_sub_le (ha : YAdm K a) (hb : YAdm K b) :
    Yn K (fun k => a k - b k) ≤ Yn K a + Yn K b := by
  have h := Yn_add_le ha hb.neg
  have e : Yn K (fun k => -b k) = Yn K b := by rw [Yn, Ysq_neg]; rfl
  rw [e] at h
  simpa only [← sub_eq_add_neg] using h

/-- the band `[1,K]` with weight `k⁻²` is dominated by the `Y_K` norm -/
lemma band_le_Ysq (ha : YAdm K a) (hK : 1 ≤ K) :
    ∫ k in (1:ℝ)..K, ‖a k‖ ^ 2 / k ^ 2 ≤ Ysq K a := by
  rw [intervalIntegral.integral_of_le hK]
  have e : ∫ k in Ioc 1 K, ‖a k‖ ^ 2 / k ^ 2 = ∫ k in Ioc 1 K, omg k * ‖a k‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun k hk => by
      have hk1 : 1 ≤ k := hk.1.le
      have hw : omg k = 1 / k ^ 2 := by
        unfold omg
        exact min_eq_right (by rw [div_le_one (by positivity)]; nlinarith)
      show ‖a k‖ ^ 2 / k ^ 2 = omg k * ‖a k‖ ^ 2
      rw [hw]; ring
  rw [e]
  exact setIntegral_mono_set ha.int
    (Filter.Eventually.of_forall fun k => mul_nonneg (omg_bounds k).1 (sq_nonneg _))
    (Filter.Eventually.of_forall fun k hk => Ioc_subset_Ioc_left zero_le_one hk)

lemma int_omg_le (K : ℝ) : ∫ k in Ioc 0 K, omg k ≤ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun k => (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) k +
      (Ioi (1:ℝ)).indicator (fun k => k ^ (-2 : ℝ)) k := ⟨_, rfl⟩
  have i1 : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have i2 : Integrable ((Ioi (1:ℝ)).indicator (fun k => k ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have ig : Integrable g := by rw [hg]; exact i1.add i2
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    rw [hg]
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) k)
      (indicator_nonneg (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _) k)
  have io : IntegrableOn omg (Ioc 0 K) :=
    IntegrableOn.of_bound measure_Ioc_lt_top omg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (omg_bounds k).1]; exact (omg_bounds k).2)
  have hle : ∀ k ∈ Ioc 0 K, omg k ≤ g k := by
    intro k hk
    rw [hg]
    show omg k ≤ (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) k +
      (Ioi (1:ℝ)).indicator (fun k => k ^ (-2 : ℝ)) k
    by_cases h1 : k ≤ 1
    · rw [indicator_of_mem (show k ∈ Ioc (0:ℝ) 1 from ⟨hk.1, h1⟩),
        indicator_of_notMem (show k ∉ Ioi (1:ℝ) from fun h => not_lt.2 h1 h), add_zero]
      exact (omg_bounds k).2
    · rw [not_le] at h1
      rw [indicator_of_notMem (show k ∉ Ioc (0:ℝ) 1 from fun h => not_le.2 h1 h.2),
        indicator_of_mem (show k ∈ Ioi (1:ℝ) from h1), zero_add, Real.rpow_neg hk.1.le,
        Real.rpow_two, ← one_div]
      exact min_le_right _ _
  have e : ∫ k, g k = 2 := by
    rw [hg, integral_add i1 i2, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioi, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  calc ∫ k in Ioc 0 K, omg k ≤ ∫ k in Ioc 0 K, g k :=
        setIntegral_mono_on io ig.integrableOn measurableSet_Ioc hle
    _ ≤ ∫ k, g k := setIntegral_le_integral ig (Filter.Eventually.of_forall hg0)
    _ = 2 := e

/-- **eq:noise**: `|a| ≤ δ` on `(0,K]` gives `‖a‖_{Y_K} ≤ √2 δ` -/
lemma Yn_le_of_bound {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ k ∈ Ioc 0 K, ‖a k‖ ≤ δ) :
    Yn K a ≤ Real.sqrt 2 * δ := by
  have io : IntegrableOn (fun k => δ ^ 2 * omg k) (Ioc 0 K) :=
    IntegrableOn.of_bound measure_Ioc_lt_top (omg_meas.const_mul _).aestronglyMeasurable (δ ^ 2)
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (omg_bounds k).1)]
        have := (omg_bounds k).2
        nlinarith [sq_nonneg δ])
  have h1 : Ysq K a ≤ ∫ k in Ioc 0 K, δ ^ 2 * omg k := by
    by_cases hi : IntegrableOn (fun k => omg k * ‖a k‖ ^ 2) (Ioc 0 K)
    · refine setIntegral_mono_on hi io measurableSet_Ioc fun k hk => ?_
      have h2 : ‖a k‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb k hk) 2
      nlinarith [(omg_bounds k).1]
    · rw [Ysq, integral_undef hi]
      exact integral_nonneg fun k => mul_nonneg (sq_nonneg _) (omg_bounds k).1
  have h3 : Ysq K a ≤ 2 * δ ^ 2 := by
    rw [integral_const_mul] at h1
    nlinarith [int_omg_le K, sq_nonneg δ]
  calc Yn K a ≤ Real.sqrt (2 * δ ^ 2) := Real.sqrt_le_sqrt h3
    _ = Real.sqrt 2 * δ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hδ]

end PaperVerify.IM2

#print axioms PaperVerify.IM2.Yn_add_le
#print axioms PaperVerify.IM2.Yn_le_of_bound
#print axioms PaperVerify.IM2.band_le_Ysq
