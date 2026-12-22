import PaperVerify.IM2SharpPhys4
import PaperVerify.IM2SharpAbs
import PaperVerify.RLMHs

/-! # thm:sharp for the `H^s` class, `s = 3 + σ`, `σ > 1/2`

`‖h‖₂ ≤ Cs ‖D‖_{Y_K} + Cβ K^{-s} ‖h‖_{H^s}` for all `K ≥ 1`, with constants depending only on
the class, where `D` is `DF(q)h` (`thm_sharp_Hs_DF`) or `F(q̃) - F(q)`, `h = q̃ - q`
(`thm_sharp_Hs_diff`).  Both follow from `thm_sharp_Hs`, stated for `Udat`.
`h` is given as `C³` data (`InterpFrac.D3`) with finite Slobodeckij seminorm of `h⁽³⁾`,
continuous on `ℝ` and zero outside `(0,1)` (so `h(0) = h(1) = 0`; no condition on `h'`).
The data term is `(∫_1^K |D|²/k²)^{1/2} ≤ ‖D‖_{Y_K}`.
Assembly: `sharp_phys` (squared estimate), `InterpFrac.interp_frac` (interpolation) and
`sharp_absorb_sq` (Young + absorption). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem D3)

/-- **thm:sharp** (`s = 3 + σ`), for the two-media data `Udat`. -/
theorem thm_sharp_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M' : MedHs σ, M.InZHs μ r R → M'.InZHs μ r R →
      ∀ D : D3, Continuous D.h0 → (∀ t, t ∉ Ioo (0:ℝ) 1 → D.h0 t = 0) → Sem σ D.h3 0 1 ≠ ⊤ →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, D.h0 x ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Udat M.q M'.q D.h0 k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(3 + σ)) * Real.sqrt (Hsq σ D.h0 D.h1 D.h2 D.h3) := by
  have hσ0 : 0 ≤ σ := by linarith
  have hQ : 0 ≤ QrS r R := by
    have := MedHs.Cσ_nonneg hσ
    have := r.nsq_nonneg
    unfold QrS; positivity
  obtain ⟨C1, C2, C3, h1, h2, h3, HP⟩ := sharp_phys hμ hQ
  obtain ⟨Cs, Cβ, hCs, hCβ, HA⟩ := sharp_absorb_sq (s := 3 + σ) (by linarith) h1 h2 h3
    (c4 := 4003) (by norm_num)
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M' hZ hZ' D hc h0 hS K hK => ?_⟩
  have hZ1 : M.InZ μ (QrS r R) := MedHs.InZHs.toInZ M hσ hZ
  have hZ1' : M'.InZ μ (QrS r R) := MedHs.InZHs.toInZ M' hσ hZ'
  have hmain := HP M.toMed M'.toMed hZ1 hZ1' D.h0 D.h1 hc h0 D.c1 D.d0 K hK
  have hI := PaperVerify.InterpFrac.interp_frac D hσ0 hS
  rw [one_div] at hI
  have hXB : (∫ x in (0:ℝ)..1, D.h0 x ^ 2) + (Sem σ D.h3 0 1).toReal ≤
      Hsq σ D.h0 D.h1 D.h2 D.h3 := by
    unfold Hsq
    linarith [int_sq_nonneg D.h1, int_sq_nonneg D.h2, int_sq_nonneg D.h3]
  have hX0 : 0 ≤ ∫ x in (0:ℝ)..1, D.h0 x ^ 2 := int_sq_nonneg _
  have hH0 : 0 ≤ ∫ x in (0:ℝ)..1, D.h1 x ^ 2 := int_sq_nonneg _
  have hB0 : 0 ≤ (Sem σ D.h3 0 1).toReal := ENNReal.toReal_nonneg
  have hY0 : 0 ≤ ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q D.h0 k‖ ^ 2 / k ^ 2 :=
    intervalIntegral.integral_nonneg hK fun k _ => by positivity
  generalize (∫ x in (0:ℝ)..1, D.h0 x ^ 2) = X at hmain hI hXB hX0 ⊢
  generalize (∫ x in (0:ℝ)..1, D.h1 x ^ 2) = H at hmain hI hH0
  generalize (Sem σ D.h3 0 1).toReal = B at hI hXB hB0
  generalize Hsq σ D.h0 D.h1 D.h2 D.h3 = N at hXB ⊢
  have hθ0 : 0 < (3 + σ)⁻¹ := by positivity
  have hXN : X ≤ N := by linarith
  have hD : H ≤ 4002 * (X ^ (1 - (3 + σ)⁻¹) * N ^ (3 + σ)⁻¹) := by
    calc H ≤ 4002 * X ^ (1 - (3 + σ)⁻¹) * (X + B) ^ (3 + σ)⁻¹ := hI
      _ ≤ 4002 * X ^ (1 - (3 + σ)⁻¹) * N ^ (3 + σ)⁻¹ := by gcongr
      _ = _ := by ring
  have hL : X ≤ X ^ (1 - (3 + σ)⁻¹) * N ^ (3 + σ)⁻¹ := by
    calc X = X ^ (1 - (3 + σ)⁻¹) * X ^ (3 + σ)⁻¹ := by
          rw [← Real.rpow_add' hX0 (by norm_num)]; norm_num
      _ ≤ X ^ (1 - (3 + σ)⁻¹) * N ^ (3 + σ)⁻¹ := by gcongr
  have hW : X + H ≤ 4003 * (X ^ (1 - (3 + σ)⁻¹) * N ^ (3 + σ)⁻¹) := by linarith
  exact HA X _ (X + H) N K hX0 hY0 (by linarith) hXN hK hW hmain

/-- **thm:sharp, derivative case** (`s = 3 + σ`):
`‖h‖₂ ≤ Cs ‖DF(q)h‖_{Y_K} + Cβ K^{-s} ‖h‖_{H^s}`. -/
theorem thm_sharp_Hs_DF {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M : MedHs σ, M.InZHs μ r R →
      ∀ D : D3, Continuous D.h0 → (∀ t, t ∉ Ioo (0:ℝ) 1 → D.h0 t = 0) → Sem σ D.h3 0 1 ≠ ⊤ →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, D.h0 x ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF M.q D.h0 k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(3 + σ)) * Real.sqrt (Hsq σ D.h0 D.h1 D.h2 D.h3) := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_Hs (R := R) hσ hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M hZ D hc h0 hS K hK => ?_⟩
  have h := H M M hZ hZ D hc h0 hS K hK
  simp only [← DF_eq_Udat] at h
  exact h

/-- **thm:sharp, two-point case** (`s = 3 + σ`):
`‖q̃ - q‖₂ ≤ Cs ‖F(q̃) - F(q)‖_{Y_K} + Cβ K^{-s} ‖q̃ - q‖_{H^s}`. -/
theorem thm_sharp_Hs_diff {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M' : MedHs σ, M.InZHs μ r R → M'.InZHs μ r R →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN M M') := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_Hs (R := R) hσ hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M' hZ hZ' K hK => ?_⟩
  have hZ1 : M.InZ μ (QrS r R) := MedHs.InZHs.toInZ M hσ hZ
  have hZ1' : M'.InZ μ (QrS r R) := MedHs.InZHs.toInZ M' hσ hZ'
  have h := H M M' hZ hZ' (diffD3 M M') (M'.qc.sub M.qc)
    (fun t ht => by simp [diffD3, M.h0 t ht, M'.h0 t ht]) (diff_fin M M').1 K hK
  have e : ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q (diffD3 M M').h0 k‖ ^ 2 / k ^ 2 =
      ∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2 := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le hK] at hk
    have hk0 : k ≠ 0 := by linarith [hk.1]
    simp only [Fdat_sub_eq_Udat hZ1 hZ1' hk0]
    rfl
  rw [e] at h
  exact h

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_sharp_Hs
#print axioms PaperVerify.IM2.thm_sharp_Hs_DF
#print axioms PaperVerify.IM2.thm_sharp_Hs_diff
