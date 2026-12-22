import PaperVerify.IM2Ynorm
import PaperVerify.IM2SharpHs

/-! # cor:consistent — media consistent with the data (`H^s` class, `s = 3 + σ`)

If `|y - F(q†)| ≤ δ` on `(0,K]`, `q ∈ Z` and `‖F_K(q) - y‖_{Y_K} ≤ η_fit`, then
`‖q - q†‖₂ ≤ Cs'(η_fit + √2 δ) + Cβ' K^{-s} ‖q - q†‖_{H^s}`  (`‖q - q†‖_{H^s} ≤ M`).
For a minimizer of `‖F_K(q) - y‖_{Y_K}` over `Z`: `‖q - q†‖₂ ≤ 2√2 Cs' δ + Cβ' K^{-s} ‖q - q†‖_{H^s}`.
The existence of a minimizer (compactness of `Z` in `L²`) is not formalized. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma measurable_Fdat (N : Med) : Measurable fun k : ℝ => Fdat N.q k := by
  have hc0 : Measurable fun k : ℝ => ((k, (0:ℝ)) : ℝ × ℝ) := measurable_id.prodMk measurable_const
  have := (measurable_imp N.qc N.h0).comp hc0
  simpa only [Function.comp_def, Fdat] using this

lemma Fdiff_le {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {k : ℝ} (hk : k ≠ 0) :
    ‖Fdat M'.q k - Fdat M.q k‖ ≤
      |k| * ((2 * Real.exp (Q / μ)) ^ 2 / μ) * ∫ t in (0:ℝ)..1, |M'.q t - M.q t| :=
  norm_udiff_le hZ.hμ M.hd M.hc1 M.h0 hZ.lb hZ.B_le M'.hd M'.hc1 M'.h0 hZ'.lb hZ'.B_le hk
    (x := 0) ⟨le_rfl, zero_le_one⟩

lemma YAdm_Fdiff {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) (K : ℝ) :
    YAdm K (fun k => Fdat M'.q k - Fdat M.q k) := by
  have hμ := hZ.hμ
  have hL : 0 ≤ ∫ t in (0:ℝ)..1, |M'.q t - M.q t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  refine YAdm.of_bound (C := |K| * ((2 * Real.exp (Q / μ)) ^ 2 / μ) *
    ∫ t in (0:ℝ)..1, |M'.q t - M.q t|) ((measurable_Fdat M').sub (measurable_Fdat M))
    fun k hk => ?_
  refine (Fdiff_le hZ hZ' hk.1.ne').trans ?_
  have hkK : |k| ≤ |K| := by
    rw [abs_of_pos hk.1, abs_of_pos (hk.1.trans_le hk.2)]; exact hk.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkK (by positivity)) hL

/-- **cor:consistent** (`s = 3 + σ`). -/
theorem cor_consistent_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ Md M : MedHs σ, Md.InZHs μ r R → M.InZHs μ r R →
      ∀ (y : ℝ → ℂ) (K δ ηfit : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) →
      Yn K (fun k => Fdat M.q k - y k) ≤ ηfit →
      Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2) ≤
        Cs * (ηfit + Real.sqrt 2 * δ) + Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M) := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_Hs_diff (R := R) hσ hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun Md M hZd hZ y K δ ηfit hy hK hδ hnoise hfit => ?_⟩
  have hZ1d : Md.InZ μ (QrS r R) := MedHs.InZHs.toInZ Md hσ hZd
  have hZ1 : M.InZ μ (QrS r R) := MedHs.InZHs.toInZ M hσ hZ
  have h := H Md M hZd hZ K hK
  have ad : YAdm K (fun k => Fdat M.q k - Fdat Md.q k) := YAdm_Fdiff hZ1d hZ1 K
  have an : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have e : (fun k => Fdat M.q k - y k) =
      fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
  have af : YAdm K (fun k => Fdat M.q k - y k) := by rw [e]; exact ad.sub an
  have e2 : (fun k => Fdat M.q k - Fdat Md.q k) =
      fun k => (Fdat M.q k - y k) + (y k - Fdat Md.q k) := by funext k; ring
  have htri : Yn K (fun k => Fdat M.q k - Fdat Md.q k) ≤ ηfit + Real.sqrt 2 * δ := by
    rw [e2]
    exact (Yn_add_le af an).trans (add_le_add hfit (Yn_le_of_bound hδ hnoise))
  have hband : Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M.q k - Fdat Md.q k‖ ^ 2 / k ^ 2) ≤
      ηfit + Real.sqrt 2 * δ :=
    (Real.sqrt_le_sqrt (band_le_Ysq ad hK)).trans htri
  calc Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2)
      ≤ Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M.q k - Fdat Md.q k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M) := h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hband hCs) le_rfl

/-- **cor:consistent, minimizers** (`s = 3 + σ`). -/
theorem cor_consistent_min_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ Md M : MedHs σ, Md.InZHs μ r R → M.InZHs μ r R →
      ∀ (y : ℝ → ℂ) (K δ : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) →
      (∀ M' : MedHs σ, M'.InZHs μ r R →
        Yn K (fun k => Fdat M.q k - y k) ≤ Yn K (fun k => Fdat M'.q k - y k)) →
      Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2) ≤
        2 * Real.sqrt 2 * Cs * δ + Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M) := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := cor_consistent_Hs (R := R) hσ hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun Md M hZd hZ y K δ hy hK hδ hnoise hmin => ?_⟩
  have h1 : Yn K (fun k => Fdat Md.q k - y k) ≤ Real.sqrt 2 * δ :=
    Yn_le_of_bound hδ fun k hk => by rw [norm_sub_rev]; exact hnoise k hk
  have h := H Md M hZd hZ y K δ (Real.sqrt 2 * δ) hy hK hδ hnoise ((hmin Md hZd).trans h1)
  calc _ ≤ _ := h
    _ = _ := by ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.cor_consistent_Hs
#print axioms PaperVerify.IM2.cor_consistent_min_Hs
