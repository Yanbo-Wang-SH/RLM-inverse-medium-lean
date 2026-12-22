import PaperVerify.IM2PipeI
import PaperVerify.IM2ConvexG
import PaperVerify.IM2StatVI4

/-! # integer `s ≥ 5` — convexity of the class `s = p + 5` -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

namespace TowI

variable {p : ℕ}

/-- `(1-t) A + t B` -/
noncomputable def cvx (A B : TowI p) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : TowI p where
  D := fun j x => (1 - t) * A.D j x + t * B.D j x
  dD := fun j hj x hx => ((A.dD j hj x hx).const_mul (1 - t)).add ((B.dD j hj x hx).const_mul t)
  cD := fun j hj => (continuousOn_const.mul (A.cD j hj)).add (continuousOn_const.mul (B.cD j hj))
  iTop := (A.iTop.const_mul (1 - t)).add (B.iTop.const_mul t)
  iTop2 := (int_cvx_le' A.iTop B.iTop A.iTop2 B.iTop2 ht0 ht1).1

lemma cvx_le (A B C : TowI p) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∀ j x, C.D j x = (1 - t) * A.D j x + t * B.D j x) :
    C.nsq ≤ (1 - t) * A.nsq + t * B.nsq := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ p + 5 := by have := Finset.mem_range.1 hj; omega
  have e : ∫ x in (0:ℝ)..1, C.D j x ^ 2 =
      ∫ x in (0:ℝ)..1, ((1 - t) * A.D j x + t * B.D j x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [h]
  rw [e]
  exact (int_cvx_le' (A.ii hj') (B.ii hj') (A.ii2 hj') (B.ii2 hj') ht0 ht1).2

lemma smul_nsq (A C : TowI p) {t : ℝ} (h : ∀ j x, C.D j x = t * A.D j x) :
    C.nsq = t ^ 2 * A.nsq := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => by simp only [h]; ring

end TowI

section medium

variable {p : ℕ}

/-- the convex combination `(1-t) q + t q̃` as a medium -/
noncomputable def cvxI (M M' : MedI p) {μ t : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + M.q x)
    (lb' : ∀ x, μ ≤ 1 + M'.q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : MedI p where
  q := fun x => (1 - t) * M.q x + t * M'.q x
  q1 := fun x => (1 - t) * M.q1 x + t * M'.q1 x
  q2 := fun x => (1 - t) * M.q2 x + t * M'.q2 x
  q3 := fun x => (1 - t) * M.q3 x + t * M'.q3 x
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
  T := TowI.cvx M.T M'.T ht0 ht1
  e0 := by funext x; show (1 - t) * M.T.D 0 x + t * M'.T.D 0 x = _; rw [M.e0, M'.e0]
  e1 := by funext x; show (1 - t) * M.T.D 1 x + t * M'.T.D 1 x = _; rw [M.e1, M'.e1]
  e2 := by funext x; show (1 - t) * M.T.D 2 x + t * M'.T.D 2 x = _; rw [M.e2, M'.e2]
  e3 := by funext x; show (1 - t) * M.T.D 3 x + t * M'.T.D 3 x = _; rw [M.e3, M'.e3]

/-- **convexity of `Z`** -/
theorem cvxI_InZ {M M' : MedI p} {μ R t : ℝ} {r : RefI p} (hZ : M.InZI μ r R)
    (hZ' : M'.InZI μ r R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cvxI M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).InZI μ r R := by
  refine ⟨hZ.hμ, fun x => (cvxI M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).hμ x, ?_⟩
  have h := TowI.cvx_le (TowI.sub r M.T) (TowI.sub r M'.T)
    (TowI.sub r (TowI.cvx M.T M'.T ht0 ht1)) ht0 ht1 (fun j x => by
      show (1 - t) * M.T.D j x + t * M'.T.D j x - r.D j x =
        (1 - t) * (M.T.D j x - r.D j x) + t * (M'.T.D j x - r.D j x)
      ring)
  have d := hZ.dist
  have d' := hZ'.dist
  show (TowI.sub r (TowI.cvx M.T M'.T ht0 ht1)).nsq ≤ R ^ 2
  have d1 : (TowI.sub r M.T).nsq ≤ R ^ 2 := d
  have d2 : (TowI.sub r M'.T).nsq ≤ R ^ 2 := d'
  nlinarith [mul_le_mul_of_nonneg_left d1 (by linarith : 0 ≤ 1 - t),
    mul_le_mul_of_nonneg_left d2 ht0]

theorem diffNI_cvx (M M' : MedI p) {μ t : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + M.q x)
    (lb' : ∀ x, μ ≤ 1 + M'.q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    diffNI M (cvxI M M' hμ lb lb' ht0 ht1) = t ^ 2 * diffNI M M' :=
  TowI.smul_nsq (TowI.sub M.T M'.T) (TowI.sub M.T (TowI.cvx M.T M'.T ht0 ht1)) fun j x => by
    show (1 - t) * M.T.D j x + t * M'.T.D j x - M.T.D j x = t * (M'.T.D j x - M.T.D j x)
    ring

end medium

section vi

theorem vi_of_fixed_I {pp : ℕ} {μ R : ℝ} (r : RefI pp) {Md M : MedI pp}
    (hZd : Md.InZI μ r R) (hZ : M.InZI μ r R) {y : ℝ → ℂ} {K δ α : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) (hα : 0 ≤ α)
    (hfix : ∀ w : MedI pp, w.InZI μ r R →
      Ysq K (objf y M.toMed M.toMed) + α * diffNI M M ≤
        Ysq K (objf y M.toMed w.toMed) + α * diffNI M w) :
    0 ≤ Yip K (fun k => Fdat M.q k - y k) (fun k => DF M.q (hd M.toMed Md.toMed) k) := by
  have hd1 : Md.InZ μ (QrI r R) := MedI.InZI.toInZ Md hZd
  have hv1 : M.InZ μ (QrI r R) := MedI.InZI.toInZ M hZ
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
  refine vi_of_min aD af (mul_nonneg hα (diffNI_nonneg M Md)) fun t ht0 ht1 => ?_
  have h := hfix _ (cvxI_InZ hZ hZd ht0.le ht1)
  rw [objf_self, diffNI_cvx M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1] at h
  have eo : objf y M.toMed (cvxI M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1).toMed =
      fun k => (t : ℂ) * DF M.q (hd M.toMed Md.toMed) k + (Fdat M.q k - y k) := by
    funext k
    have eh : hd M.toMed (cvxI M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1).toMed =
        fun x => t * hd M.toMed Md.toMed x := by
      funext x
      show (1 - t) * M.q x + t * Md.q x - M.q x = t * (Md.q x - M.q x)
      ring
    simp only [objf]
    rw [eh, DF_smul]; ring
  rw [eo] at h
  nlinarith [mul_nonneg hα (diffNI_nonneg M M)]

theorem prop_stat_fixed_I {pp : ℕ} {μ R : ℝ} (hμ : 0 < μ) (r : RefI pp) :
    ∃ Cs Cβ CR : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ CR ∧ ∀ Md M : MedI pp, Md.InZI μ r R →
      M.InZI μ r R → ∀ (y : ℝ → ℂ) (K δ α : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) → 0 ≤ α →
      (∀ w : MedI pp, w.InZI μ r R →
        Ysq K (objf y M.toMed M.toMed) + α * diffNI M M ≤
          Ysq K (objf y M.toMed w.toMed) + α * diffNI M w) →
      2 * CR * Cs * Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) ≤ 1 →
      L2d M.toMed Md.toMed ≤ 4 * Real.sqrt 2 * Cs * δ +
        5 / 2 * (Cβ * K ^ (-((pp:ℝ) + 5)) * Real.sqrt (diffNI Md M)) := by
  obtain ⟨Cs, Cβ, CR, h1, h2, h3, H⟩ := prop_stat_I (R := R) hμ r
  refine ⟨Cs, Cβ, CR, h1, h2, h3, ?_⟩
  intro Md M hZd hZ y K δ α hy hK hδ hnoise hα hfix hsm
  exact H Md M hZd hZ y K δ hy hK hδ hnoise (vi_of_fixed_I r hZd hZ hy hnoise hα hfix) hsm

end vi

end PaperVerify.IM2

#print axioms PaperVerify.IM2.cvxI_InZ
#print axioms PaperVerify.IM2.vi_of_fixed_I
#print axioms PaperVerify.IM2.prop_stat_fixed_I
