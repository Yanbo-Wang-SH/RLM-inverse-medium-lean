import PaperVerify.IM2Ynorm

/-! # the real inner product of `Y_K`

`Yip K a b = Re ∫_0^K ω a \bar b`, Cauchy–Schwarz `|⟨a,b⟩| ≤ ‖a‖‖b‖`, and the expansion of
`⟨e - ξ, -e - R⟩` used in prop:stat. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

noncomputable def Yip (K : ℝ) (a b : ℝ → ℂ) : ℝ :=
  ∫ k in Ioc 0 K, omg k * (a k * (starRingEnd ℂ) (b k)).re

variable {K : ℝ} {a b : ℝ → ℂ}

lemma re_mul_conj_le (z w : ℂ) : |(z * (starRingEnd ℂ) w).re| ≤ ‖z‖ * ‖w‖ := by
  have h := Complex.abs_re_le_norm (z * (starRingEnd ℂ) w)
  rwa [norm_mul, Complex.norm_conj] at h

lemma Yuv_int (ha : YAdm K a) (hb : YAdm K b) :
    IntegrableOn (fun k => omg k * (‖a k‖ * ‖b k‖)) (Ioc 0 K) := by
  refine Integrable.mono' ((ha.int.const_mul (1 / 2)).add (hb.int.const_mul (1 / 2)))
    (omg_meas.mul (ha.meas.norm.mul hb.meas.norm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => ?_)
  have h0 := (omg_bounds k).1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
  show omg k * (‖a k‖ * ‖b k‖) ≤ 1 / 2 * (omg k * ‖a k‖ ^ 2) + 1 / 2 * (omg k * ‖b k‖ ^ 2)
  nlinarith [mul_nonneg h0 (sq_nonneg (‖a k‖ - ‖b k‖))]

lemma Yip_int (ha : YAdm K a) (hb : YAdm K b) :
    IntegrableOn (fun k => omg k * (a k * (starRingEnd ℂ) (b k)).re) (Ioc 0 K) := by
  refine Integrable.mono' (Yuv_int ha hb)
    (omg_meas.mul (Complex.measurable_re.comp
      (ha.meas.mul (Complex.continuous_conj.measurable.comp hb.meas)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => ?_)
  have h0 := (omg_bounds k).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (re_mul_conj_le _ _) h0

/-- Cauchy–Schwarz for `∫ ω |a| |b|` -/
lemma Ycs (ha : YAdm K a) (hb : YAdm K b) :
    ∫ k in Ioc 0 K, omg k * (‖a k‖ * ‖b k‖) ≤ Yn K a * Yn K b := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun k => Real.sqrt (omg k) * ‖a k‖ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun k => Real.sqrt (omg k) * ‖b k‖ := ⟨_, rfl⟩
  have hu2 : ∀ k, u k ^ 2 = omg k * ‖a k‖ ^ 2 := fun k => by
    rw [hu]; show (Real.sqrt (omg k) * ‖a k‖) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (omg_bounds k).1]
  have hv2 : ∀ k, v k ^ 2 = omg k * ‖b k‖ ^ 2 := fun k => by
    rw [hv]; show (Real.sqrt (omg k) * ‖b k‖) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (omg_bounds k).1]
  have huv : ∀ k, u k * v k = omg k * (‖a k‖ * ‖b k‖) := fun k => by
    rw [hu, hv]
    show Real.sqrt (omg k) * ‖a k‖ * (Real.sqrt (omg k) * ‖b k‖) = _
    have := Real.mul_self_sqrt (omg_bounds k).1
    calc Real.sqrt (omg k) * ‖a k‖ * (Real.sqrt (omg k) * ‖b k‖)
        = Real.sqrt (omg k) * Real.sqrt (omg k) * (‖a k‖ * ‖b k‖) := by ring
      _ = _ := by rw [this]
  have iu : IntegrableOn (fun k => u k ^ 2) (Ioc 0 K) := by simpa only [hu2] using ha.int
  have iv : IntegrableOn (fun k => v k ^ 2) (Ioc 0 K) := by simpa only [hv2] using hb.int
  have iuv : IntegrableOn (fun k => u k * v k) (Ioc 0 K) := by
    simpa only [huv] using Yuv_int ha hb
  have hcs := cs_setIntegral iu iv iuv
  have eA : ∫ k in Ioc 0 K, u k ^ 2 = Ysq K a := by simp only [hu2]; rfl
  have eB : ∫ k in Ioc 0 K, v k ^ 2 = Ysq K b := by simp only [hv2]; rfl
  rw [eA, eB] at hcs
  have h := Real.abs_le_sqrt hcs
  rw [Real.sqrt_mul (Ysq_nonneg K a)] at h
  have e : ∫ k in Ioc 0 K, omg k * (‖a k‖ * ‖b k‖) = ∫ k in Ioc 0 K, u k * v k := by
    simp only [huv]
  rw [e]
  exact (le_abs_self _).trans h

/-- Cauchy–Schwarz in `Y_K` -/
theorem abs_Yip_le (ha : YAdm K a) (hb : YAdm K b) : |Yip K a b| ≤ Yn K a * Yn K b := by
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc 0 K)) (Yuv_int ha hb)
    (f := fun k => omg k * (a k * (starRingEnd ℂ) (b k)).re)
    (Filter.Eventually.of_forall fun k => by
      have h0 := (omg_bounds k).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (re_mul_conj_le _ _) h0)
  rw [Real.norm_eq_abs] at h
  exact h.trans (Ycs ha hb)

/-- `⟨e - ξ, -e - R⟩ = -‖e‖² - ⟨e,R⟩ + ⟨ξ,e⟩ + ⟨ξ,R⟩` -/
lemma Yip_expand {e ξ R : ℝ → ℂ} (he : YAdm K e) (hξ : YAdm K ξ) (hR : YAdm K R) :
    Yip K (fun k => e k - ξ k) (fun k => -e k - R k) =
      -Ysq K e - Yip K e R + Yip K ξ e + Yip K ξ R := by
  have i1 := he.int
  have i2 := Yip_int he hR
  have i3 := Yip_int hξ he
  have i4 := Yip_int hξ hR
  have hpt : ∀ k, omg k * ((e k - ξ k) * (starRingEnd ℂ) (-e k - R k)).re =
      -(omg k * ‖e k‖ ^ 2) - omg k * (e k * (starRingEnd ℂ) (R k)).re +
        omg k * (ξ k * (starRingEnd ℂ) (e k)).re + omg k * (ξ k * (starRingEnd ℂ) (R k)).re := by
    intro k
    have h1 : (e k * (starRingEnd ℂ) (e k)).re = ‖e k‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : (e k - ξ k) * (starRingEnd ℂ) (-e k - R k) =
        -(e k * (starRingEnd ℂ) (e k)) - e k * (starRingEnd ℂ) (R k) +
          ξ k * (starRingEnd ℂ) (e k) + ξ k * (starRingEnd ℂ) (R k) := by
      rw [map_sub, map_neg]; ring
    rw [h2, Complex.add_re, Complex.add_re, Complex.sub_re, Complex.neg_re, h1]
    ring
  have j1 : IntegrableOn (fun k => -(omg k * ‖e k‖ ^ 2)) (Ioc 0 K) := i1.neg
  have j12 : IntegrableOn (fun k => -(omg k * ‖e k‖ ^ 2) -
      omg k * (e k * (starRingEnd ℂ) (R k)).re) (Ioc 0 K) := j1.sub i2
  have j123 : IntegrableOn (fun k => -(omg k * ‖e k‖ ^ 2) -
      omg k * (e k * (starRingEnd ℂ) (R k)).re +
      omg k * (ξ k * (starRingEnd ℂ) (e k)).re) (Ioc 0 K) := j12.add i3
  have e0 : Yip K (fun k => e k - ξ k) (fun k => -e k - R k) =
      ∫ k in Ioc 0 K, (-(omg k * ‖e k‖ ^ 2) - omg k * (e k * (starRingEnd ℂ) (R k)).re +
        omg k * (ξ k * (starRingEnd ℂ) (e k)).re + omg k * (ξ k * (starRingEnd ℂ) (R k)).re) := by
    unfold Yip
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [e0, integral_add j123 i4, integral_add j12 i3, integral_sub j1 i2, integral_neg]
  rfl

end PaperVerify.IM2

#print axioms PaperVerify.IM2.abs_Yip_le
#print axioms PaperVerify.IM2.Yip_expand
