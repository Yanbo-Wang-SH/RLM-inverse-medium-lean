import PaperVerify.IM2Stat
import PaperVerify.IM2Convex

/-! # prop:stat, the convexity step

A fixed point `q` of the map `v ↦ argmin_w ‖DF(v)(w - v) + F(v) - y‖²_Y + α‖w - v‖²_{H^s}` over
the convex class `Z` satisfies the variational inequality
`⟨F(q) - y, DF(q)(q† - q)⟩_Y ≥ 0`: compare the value at `q` with the value at
`q + t(q† - q) ∈ Z` and let `t → 0`.  Combined with `prop_stat_Hs` this gives prop:stat with the
fixed-point hypothesis. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

section abstract

variable {K : ℝ} {D f : ℝ → ℂ}

lemma Ysq_lin (hD : YAdm K D) (hf : YAdm K f) (t : ℝ) :
    Ysq K (fun k => (t : ℂ) * D k + f k) = t ^ 2 * Ysq K D + 2 * t * Yip K f D + Ysq K f := by
  have hpt : ∀ k, omg k * ‖(t : ℂ) * D k + f k‖ ^ 2 =
      t ^ 2 * (omg k * ‖D k‖ ^ 2) + 2 * t * (omg k * (f k * (starRingEnd ℂ) (D k)).re) +
        omg k * ‖f k‖ ^ 2 := by
    intro k
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have i1 : IntegrableOn (fun k => t ^ 2 * (omg k * ‖D k‖ ^ 2)) (Ioc 0 K) := hD.int.const_mul _
  have i2 : IntegrableOn (fun k => 2 * t * (omg k * (f k * (starRingEnd ℂ) (D k)).re))
      (Ioc 0 K) := (Yip_int hf hD).const_mul _
  have i12 : IntegrableOn (fun k => t ^ 2 * (omg k * ‖D k‖ ^ 2) +
      2 * t * (omg k * (f k * (starRingEnd ℂ) (D k)).re)) (Ioc 0 K) := i1.add i2
  have i3 : IntegrableOn (fun k => omg k * ‖f k‖ ^ 2) (Ioc 0 K) := hf.int
  have e0 : Ysq K (fun k => (t : ℂ) * D k + f k) =
      ∫ k in Ioc 0 K, (t ^ 2 * (omg k * ‖D k‖ ^ 2) +
        2 * t * (omg k * (f k * (starRingEnd ℂ) (D k)).re) + omg k * ‖f k‖ ^ 2) := by
    unfold Ysq
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [e0, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
  rfl

/-- the first-order condition at a minimiser along a segment -/
lemma vi_of_min (hD : YAdm K D) (hf : YAdm K f) {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Ysq K f ≤ Ysq K (fun k => (t : ℂ) * D k + f k) + t ^ 2 * c) :
    0 ≤ Yip K f D := by
  by_contra hneg
  push_neg at hneg
  have hA : 0 ≤ Ysq K D + c := add_nonneg (Ysq_nonneg K D) hc
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (-Yip K f D / (Ysq K D + c + 1)) := ⟨_, rfl⟩
  have hq : 0 < -Yip K f D / (Ysq K D + c + 1) := div_pos (by linarith) (by linarith)
  have ht0 : 0 < t := by rw [ht]; exact lt_min one_pos hq
  have ht1 : t ≤ 1 := by rw [ht]; exact min_le_left _ _
  have ht2 : t * (Ysq K D + c + 1) ≤ -Yip K f D := by
    have : t ≤ -Yip K f D / (Ysq K D + c + 1) := by rw [ht]; exact min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have h := hmin t ht0 ht1
  rw [Ysq_lin hD hf] at h
  have hlt : 0 < -(t * (Ysq K D + c) + 2 * Yip K f D) := by nlinarith
  nlinarith [mul_pos ht0 hlt]

end abstract

lemma DF_smul (q h : ℝ → ℝ) (t k : ℝ) : DF q (fun x => t * h x) k = (t : ℂ) * DF q h k := by
  have e : ∫ x in (0:ℝ)..1, ((t * h x : ℝ) : ℂ) * Ef q k x =
      (t : ℂ) * ∫ x in (0:ℝ)..1, (h x : ℂ) * Ef q k x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by
      show ((t * h x : ℝ) : ℂ) * Ef q k x = (t : ℂ) * ((h x : ℂ) * Ef q k x)
      push_cast; ring
  simp only [DF]
  rw [e]; ring

lemma objf_self (y : ℝ → ℂ) (M : Med) : objf y M M = fun k => Fdat M.q k - y k := by
  funext k
  simp only [objf, DF, hd, sub_self, Complex.ofReal_zero, zero_mul,
    intervalIntegral.integral_zero, mul_zero, zero_add]

/-- **prop:stat, convexity step** (`s = 3 + σ`): a fixed point satisfies the variational
inequality. -/
theorem vi_of_fixed_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefS σ) {Md M : MedHs σ}
    (hZd : Md.InZHs μ r R) (hZ : M.InZHs μ r R) {y : ℝ → ℂ} {K δ α : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) (hα : 0 ≤ α)
    (hfix : ∀ w : MedHs σ, w.InZHs μ r R →
      Ysq K (objf y M.toMed M.toMed) + α * diffN M M ≤
        Ysq K (objf y M.toMed w.toMed) + α * diffN M w) :
    0 ≤ Yip K (fun k => Fdat M.q k - y k) (fun k => DF M.q (hd M.toMed Md.toMed) k) := by
  have hd1 : Md.InZ μ (QrS r R) := MedHs.InZHs.toInZ Md hσ hZd
  have hv1 : M.InZ μ (QrS r R) := MedHs.InZHs.toInZ M hσ hZ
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
  refine vi_of_min aD af (mul_nonneg hα (diffN_nonneg M Md)) fun t ht0 ht1 => ?_
  have h := hfix _ (cvx_InZ hZ hZd ht0.le ht1)
  rw [objf_self, diffN_cvx M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1] at h
  have eo : objf y M.toMed (cvx M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1).toMed =
      fun k => (t : ℂ) * DF M.q (hd M.toMed Md.toMed) k + (Fdat M.q k - y k) := by
    funext k
    have eh : hd M.toMed (cvx M Md hZ.hμ hZ.lb hZd.lb ht0.le ht1).toMed =
        fun x => t * hd M.toMed Md.toMed x := by
      funext x
      show (1 - t) * M.q x + t * Md.q x - M.q x = t * (Md.q x - M.q x)
      ring
    simp only [objf]
    rw [eh, DF_smul]; ring
  rw [eo] at h
  nlinarith [mul_nonneg hα (diffN_nonneg M M)]

/-- **prop:stat** (`s = 3 + σ`) with the fixed-point hypothesis. -/
theorem prop_stat_fixed_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ CR : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ CR ∧ ∀ Md M : MedHs σ, Md.InZHs μ r R →
      M.InZHs μ r R → ∀ (y : ℝ → ℂ) (K δ α : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) → 0 ≤ α →
      (∀ w : MedHs σ, w.InZHs μ r R →
        Ysq K (objf y M.toMed M.toMed) + α * diffN M M ≤
          Ysq K (objf y M.toMed w.toMed) + α * diffN M w) →
      2 * CR * Cs * Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) ≤ 1 →
      L2d M.toMed Md.toMed ≤ 4 * Real.sqrt 2 * Cs * δ +
        5 / 2 * (Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M)) := by
  obtain ⟨Cs, Cβ, CR, h1, h2, h3, H⟩ := prop_stat_Hs (R := R) hσ hμ r
  refine ⟨Cs, Cβ, CR, h1, h2, h3, ?_⟩
  intro Md M hZd hZ y K δ α hy hK hδ hnoise hα hfix hsm
  exact H Md M hZd hZ y K δ hy hK hδ hnoise (vi_of_fixed_Hs hσ r hZd hZ hy hnoise hα hfix) hsm

end PaperVerify.IM2

#print axioms PaperVerify.IM2.vi_of_fixed_Hs
#print axioms PaperVerify.IM2.prop_stat_fixed_Hs
