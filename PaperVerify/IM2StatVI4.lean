import PaperVerify.IM2StatVI
import PaperVerify.IM2H4

/-! # prop:stat, the convexity step for `s = 4`

Convexity of the `H⁴` class, `‖q_t - q‖²_{H⁴} = t²‖q̃ - q‖²_{H⁴}`, and prop:stat with the
fixed-point hypothesis. -/

open MeasureTheory Set Filter

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- convexity of `∫ (·)²`, integrable version -/
lemma int_cvx_le' {u v : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    IntervalIntegrable (fun x => ((1 - t) * u x + t * v x) ^ 2) volume 0 1 ∧
    ∫ x in (0:ℝ)..1, ((1 - t) * u x + t * v x) ^ 2 ≤
      (1 - t) * (∫ x in (0:ℝ)..1, u x ^ 2) + t * ∫ x in (0:ℝ)..1, v x ^ 2 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have i1 : IntervalIntegrable (fun x => (1 - t) * u x ^ 2) volume 0 1 := hu2.const_mul _
  have i2 : IntervalIntegrable (fun x => t * v x ^ 2) volume 0 1 := hv2.const_mul _
  have i12 : IntervalIntegrable (fun x => (1 - t) * u x ^ 2 + t * v x ^ 2) volume 0 1 := i1.add i2
  have pt : ∀ x, ((1 - t) * u x + t * v x) ^ 2 ≤ (1 - t) * u x ^ 2 + t * v x ^ 2 := fun x => by
    nlinarith [mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (u x - v x))]
  have iL : IntervalIntegrable (fun x => ((1 - t) * u x + t * v x) ^ 2) volume 0 1 := by
    refine i12.mono_fun'
      ((((hu.const_mul (1 - t)).add (hv.const_mul t)).def'.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.pow_apply, Pi.add_apply, Real.norm_eq_abs, abs_pow, sq_abs]
    exact pt x
  refine ⟨iL, ?_⟩
  have h := intervalIntegral.integral_mono_on zero_le_one iL i12 fun x _ => pt x
  rwa [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h

/-- the convex combination `(1-t) q + t q̃` as an `H⁴` medium -/
noncomputable def cvx4 (M M' : MedH4) {μ t : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + M.q x)
    (lb' : ∀ x, μ ≤ 1 + M'.q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : MedH4 where
  q := fun x => (1 - t) * M.q x + t * M'.q x
  q1 := fun x => (1 - t) * M.q1 x + t * M'.q1 x
  q2 := fun x => (1 - t) * M.q2 x + t * M'.q2 x
  q3 := fun x => (1 - t) * M.q3 x + t * M'.q3 x
  q4 := fun x => (1 - t) * M.q4 x + t * M'.q4 x
  μ0 := μ
  hμ0 := hμ
  hd := fun x => ((M.hd x).const_mul (1 - t)).add ((M'.hd x).const_mul t)
  hc1 := (continuous_const.mul M.hc1).add (continuous_const.mul M'.hc1)
  h0 := fun x hx => by simp [M.h0 x hx, M'.h0 x hx]
  hμ := fun x => by
    have a := mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith [lb x] : 0 ≤ 1 + M.q x - μ)
    have b := mul_nonneg ht0 (by linarith [lb' x] : 0 ≤ 1 + M'.q x - μ)
    nlinarith
  hd2 := fun x hx => ((M.hd2 x hx).const_mul (1 - t)).add ((M'.hd2 x hx).const_mul t)
  hd3 := fun x hx => ((M.hd3 x hx).const_mul (1 - t)).add ((M'.hd3 x hx).const_mul t)
  hc2 := (continuousOn_const.mul M.hc2).add (continuousOn_const.mul M'.hc2)
  hc3 := (continuousOn_const.mul M.hc3).add (continuousOn_const.mul M'.hc3)
  hm2 := (M.hm2.const_mul _).add (M'.hm2.const_mul _)
  hd4 := fun x hx => ((M.hd4 x hx).const_mul (1 - t)).add ((M'.hd4 x hx).const_mul t)
  i4 := (M.i4.const_mul (1 - t)).add (M'.i4.const_mul t)
  i4s := (int_cvx_le' M.i4 M'.i4 M.i4s M'.i4s ht0 ht1).1

/-- **convexity of `Z`** (`s = 4`) -/
theorem cvx4_InZ {M M' : MedH4} {μ R t : ℝ} {r : Ref4} (hZ : M.InZH4 μ r R)
    (hZ' : M'.InZH4 μ r R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).InZH4 μ r R := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨hZ.hμ, fun x => (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).hμ x, ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := M.cont
  obtain ⟨b0, b1, b2, b3⟩ := M'.cont
  have e0 := int_cvx_le (u := fun x => M.q x - r.r0 x) (v := fun x => M'.q x - r.r0 x)
    (a0.sub r.c0) (b0.sub r.c0) ht0 ht1
  have e1 := int_cvx_le (u := fun x => M.q1 x - r.r1 x) (v := fun x => M'.q1 x - r.r1 x)
    (a1.sub r.c1) (b1.sub r.c1) ht0 ht1
  have e2 := int_cvx_le (u := fun x => M.q2 x - r.r2 x) (v := fun x => M'.q2 x - r.r2 x)
    (a2.sub r.c2) (b2.sub r.c2) ht0 ht1
  have e3 := int_cvx_le (u := fun x => M.q3 x - r.r3 x) (v := fun x => M'.q3 x - r.r3 x)
    (a3.sub r.c3) (b3.sub r.c3) ht0 ht1
  have e4 := (int_cvx_le' (u := fun x => M.q4 x - r.r4 x) (v := fun x => M'.q4 x - r.r4 x)
    (M.i4.sub r.i4) (M'.i4.sub r.i4) (ii_sq_sub M.i4 r.i4 M.i4s r.i4s)
    (ii_sq_sub M'.i4 r.i4 M'.i4s r.i4s) ht0 ht1).2
  have d := hZ.dist
  have d' := hZ'.dist
  have f0 : (fun x => (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q x - r.r0 x) =
      fun x => (1 - t) * (M.q x - r.r0 x) + t * (M'.q x - r.r0 x) := by
    funext x; show (1 - t) * M.q x + t * M'.q x - r.r0 x = _; ring
  have f1 : (fun x => (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q1 x - r.r1 x) =
      fun x => (1 - t) * (M.q1 x - r.r1 x) + t * (M'.q1 x - r.r1 x) := by
    funext x; show (1 - t) * M.q1 x + t * M'.q1 x - r.r1 x = _; ring
  have f2 : (fun x => (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q2 x - r.r2 x) =
      fun x => (1 - t) * (M.q2 x - r.r2 x) + t * (M'.q2 x - r.r2 x) := by
    funext x; show (1 - t) * M.q2 x + t * M'.q2 x - r.r2 x = _; ring
  have f3 : (fun x => (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q3 x - r.r3 x) =
      fun x => (1 - t) * (M.q3 x - r.r3 x) + t * (M'.q3 x - r.r3 x) := by
    funext x; show (1 - t) * M.q3 x + t * M'.q3 x - r.r3 x = _; ring
  have f4 : (fun x => (cvx4 M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q4 x - r.r4 x) =
      fun x => (1 - t) * (M.q4 x - r.r4 x) + t * (M'.q4 x - r.r4 x) := by
    funext x; show (1 - t) * M.q4 x + t * M'.q4 x - r.r4 x = _; ring
  unfold MedH4.dist2 H4sq at d d' ⊢
  rw [f0, f1, f2, f3, f4]
  nlinarith [mul_le_mul_of_nonneg_left d h1t, mul_le_mul_of_nonneg_left d' ht0]

theorem N4_cvx4 (M M' : MedH4) {μ t : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + M.q x)
    (lb' : ∀ x, μ ≤ 1 + M'.q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (diffData M (cvx4 M M' hμ lb lb' ht0 ht1)).N4 = t ^ 2 * (diffData M M').N4 := by
  have g0 : (diffData M (cvx4 M M' hμ lb lb' ht0 ht1)).h0 = fun x => t * (diffData M M').h0 x := by
    funext x; show (1 - t) * M.q x + t * M'.q x - M.q x = t * (M'.q x - M.q x); ring
  have g1 : (diffData M (cvx4 M M' hμ lb lb' ht0 ht1)).h1 = fun x => t * (diffData M M').h1 x := by
    funext x; show (1 - t) * M.q1 x + t * M'.q1 x - M.q1 x = t * (M'.q1 x - M.q1 x); ring
  have g2 : (diffData M (cvx4 M M' hμ lb lb' ht0 ht1)).h2 = fun x => t * (diffData M M').h2 x := by
    funext x; show (1 - t) * M.q2 x + t * M'.q2 x - M.q2 x = t * (M'.q2 x - M.q2 x); ring
  have g3 : (diffData M (cvx4 M M' hμ lb lb' ht0 ht1)).h3 = fun x => t * (diffData M M').h3 x := by
    funext x; show (1 - t) * M.q3 x + t * M'.q3 x - M.q3 x = t * (M'.q3 x - M.q3 x); ring
  have g4 : (diffData M (cvx4 M M' hμ lb lb' ht0 ht1)).h4 = fun x => t * (diffData M M').h4 x := by
    funext x; show (1 - t) * M.q4 x + t * M'.q4 x - M.q4 x = t * (M'.q4 x - M.q4 x); ring
  have hs : ∀ f : ℝ → ℝ, ∫ x in (0:ℝ)..1, (t * f x) ^ 2 = t ^ 2 * ∫ x in (0:ℝ)..1, f x ^ 2 :=
    fun f => by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
  unfold PaperVerify.Interp.Data.N4
  rw [g0, g1, g2, g3, g4, hs, hs, hs, hs, hs]
  ring

/-- **prop:stat, convexity step** (`s = 4`) -/
theorem vi_of_fixed_H4 {μ R : ℝ} (r : Ref4) {Md M : MedH4}
    (hZd : Md.InZH4 μ r R) (hZ : M.InZH4 μ r R) {y : ℝ → ℂ} {K δ α : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) (hα : 0 ≤ α)
    (hfix : ∀ w : MedH4, w.InZH4 μ r R →
      Ysq K (objf y M.toMed M.toMed) + α * (diffData M M).N4 ≤
        Ysq K (objf y M.toMed w.toMed) + α * (diffData M w).N4) :
    0 ≤ Yip K (fun k => Fdat M.q k - y k) (fun k => DF M.q (hd M.toMed Md.toMed) k) := by
  have hd1 : Md.InZ μ (Qr r R) := MedH4.InZH4.toInZ Md hZd
  have hv1 : M.InZ μ (Qr r R) := MedH4.InZH4.toInZ M hZ
  have ae : YAdm K (fun k => Fdat M.q k - Fdat Md.q k) := YAdm_Fdiff hd1 hv1 K
  have aξ : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have aR : YAdm K (Rem M.toMed Md.toMed) := YAdm_Rem hv1 hd1 K
  have e1 : (fun k => Fdat M.q k - y k) =
      fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
  have e2 : (fun k => DF M.q (hd M.toMed Md.toMed) k) =
      fun k => -(Fdat M.q k - Fdat Md.q k) - Rem M.toMed Md.toMed k := by
    funext k; simp only [Rem]; ring
  have af : YAdm K (fun k => Fdat M.q k - y k) := by rw [e1]; exact ae.sub aξ
  have aD : YAdm K (fun k => DF M.q (hd M.toMed Md.toMed) k) := by rw [e2]; exact ae.neg.sub aR
  refine vi_of_min aD af (mul_nonneg hα (N4_nonneg4 M Md)) fun t ht0 ht1 => ?_
  have h := hfix _ (cvx4_InZ hZ hZd ht0.le ht1)
  rw [objf_self, N4_cvx4 M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1] at h
  have eo : objf y M.toMed (cvx4 M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1).toMed =
      fun k => (t : ℂ) * DF M.q (hd M.toMed Md.toMed) k + (Fdat M.q k - y k) := by
    funext k
    have eh : hd M.toMed (cvx4 M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1).toMed =
        fun x => t * hd M.toMed Md.toMed x := by
      funext x
      show (1 - t) * M.q x + t * Md.q x - M.q x = t * (Md.q x - M.q x)
      ring
    simp only [objf]
    rw [eh, DF_smul]; ring
  rw [eo] at h
  nlinarith [mul_nonneg hα (N4_nonneg4 M M)]

/-- **prop:stat** (`s = 4`) with the fixed-point hypothesis. -/
theorem prop_stat_fixed_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ CR : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ CR ∧ ∀ Md M : MedH4, Md.InZH4 μ r R →
      M.InZH4 μ r R → ∀ (y : ℝ → ℂ) (K δ α : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) → 0 ≤ α →
      (∀ w : MedH4, w.InZH4 μ r R →
        Ysq K (objf y M.toMed M.toMed) + α * (diffData M M).N4 ≤
          Ysq K (objf y M.toMed w.toMed) + α * (diffData M w).N4) →
      2 * CR * Cs * Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) ≤ 1 →
      L2d M.toMed Md.toMed ≤ 4 * Real.sqrt 2 * Cs * δ +
        5 / 2 * (Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4)) := by
  obtain ⟨Cs, Cβ, CR, h1, h2, h3, H⟩ := prop_stat_H4 (R := R) hμ r
  refine ⟨Cs, Cβ, CR, h1, h2, h3, ?_⟩
  intro Md M hZd hZ y K δ α hy hK hδ hnoise hα hfix hsm
  exact H Md M hZd hZ y K δ hy hK hδ hnoise (vi_of_fixed_H4 r hZd hZ hy hnoise hα hfix) hsm

end PaperVerify.IM2

#print axioms PaperVerify.IM2.cvx4_InZ
#print axioms PaperVerify.IM2.vi_of_fixed_H4
#print axioms PaperVerify.IM2.prop_stat_fixed_H4
