import PaperVerify.IM2SharpPhys4
import PaperVerify.IM2SharpAbs
import PaperVerify.RLMH4

/-! # thm:sharp for the `H⁴` class (`s = 4`)

`‖h‖₂ ≤ Cs ‖D‖_{Y_K} + Cβ K^{-4} ‖h‖_{H⁴}` for all `K ≥ 1`, where `D` is `DF(q)h` with
`h = q₂ - q₁`, `q, q₁, q₂ ∈ Z` (`thm_sharp_H4_DF`), or `F(q̃) - F(q)`, `h = q̃ - q`
(`thm_sharp_H4_diff`).  The interpolation inequality is `Interp.interp`, which is proved for
`h = h' = 0` at both endpoints; so in the derivative case the direction is taken in `Z - Z`
(as in (A1) of the paper), not an arbitrary `h ∈ H⁴ ∩ H¹₀`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- **thm:sharp** (`s = 4`), for the two-media data `Udat`. -/
theorem thm_sharp_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M' : MedH4, M.InZH4 μ r R → M'.InZH4 μ r R →
      ∀ D : PaperVerify.Interp.Data, Continuous D.h0 → (∀ t, t ∉ Ioo (0:ℝ) 1 → D.h0 t = 0) →
      D.h1 1 = 0 → ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, D.h0 x ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Udat M.q M'.q D.h0 k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(4:ℝ)) * Real.sqrt D.N4 := by
  have hQ : 0 ≤ Qr r R := by unfold Qr; positivity
  obtain ⟨Kc, hKc, hKc0⟩ : ∃ Kc : ℝ,
      Kc = (1 + 2 * (209 ^ 2 * 82)) ^ 3 * (1 + 2 * (5 * 846720 ^ 2 * 82)) ∧ 0 ≤ Kc :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C1, C2, C3, h1, h2, h3, HP⟩ := sharp_phys hμ hQ
  obtain ⟨Cs, Cβ, hCs, hCβ, HA⟩ := sharp_absorb_sq (s := 4) (by norm_num) h1 h2 h3
    (c4 := 1 + Kc ^ (4:ℝ)⁻¹) (add_nonneg zero_le_one (Real.rpow_nonneg hKc0 _))
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M' hZ hZ' D hc h0 y1 K hK => ?_⟩
  have hZ1 : M.InZ μ (Qr r R) := MedH4.InZH4.toInZ M hZ
  have hZ1' : M'.InZ μ (Qr r R) := MedH4.InZH4.toInZ M' hZ'
  have hmain := HP M.toMed M'.toMed hZ1 hZ1' D.h0 D.h1 hc h0 D.c1 D.d0 K hK
  have hI := PaperVerify.Interp.interp D (h0 1 (by simp)) y1
  rw [← hKc] at hI
  have hXN : (∫ x in (0:ℝ)..1, D.h0 x ^ 2) ≤ D.N4 := by
    unfold PaperVerify.Interp.Data.N4
    linarith [int_sq_nonneg D.h1, int_sq_nonneg D.h2, int_sq_nonneg D.h3, int_sq_nonneg D.h4]
  have hX0 : 0 ≤ ∫ x in (0:ℝ)..1, D.h0 x ^ 2 := int_sq_nonneg _
  have hH0 : 0 ≤ ∫ x in (0:ℝ)..1, D.h1 x ^ 2 := int_sq_nonneg _
  have hY0 : 0 ≤ ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q D.h0 k‖ ^ 2 / k ^ 2 :=
    intervalIntegral.integral_nonneg hK fun k _ => by positivity
  generalize (∫ x in (0:ℝ)..1, D.h0 x ^ 2) = X at hmain hI hXN hX0 ⊢
  generalize (∫ x in (0:ℝ)..1, D.h1 x ^ 2) = H at hmain hI hH0
  generalize D.N4 = N at hI hXN ⊢
  have hN0 : 0 ≤ N := hX0.trans hXN
  have hP0 : 0 ≤ X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg hN0 _)
  have e : (Kc ^ (4:ℝ)⁻¹ * (X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹)) ^ 4 = Kc * X ^ 3 * N := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (Kc ^ (4:ℝ)⁻¹),
      ← Real.rpow_natCast (X ^ (1 - (4:ℝ)⁻¹)), ← Real.rpow_natCast (N ^ (4:ℝ)⁻¹),
      ← Real.rpow_mul hKc0, ← Real.rpow_mul hX0, ← Real.rpow_mul hN0]
    have e1 : (4:ℝ)⁻¹ * ((4 : ℕ) : ℝ) = 1 := by norm_num
    have e2 : (1 - (4:ℝ)⁻¹) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [e1, e2, Real.rpow_one, Real.rpow_one, Real.rpow_natCast]
    ring
  have hD : H ≤ Kc ^ (4:ℝ)⁻¹ * (X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹) := by
    have h4 : H ^ 4 ≤ (Kc ^ (4:ℝ)⁻¹ * (X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹)) ^ 4 := by
      rw [e]; exact hI
    exact le_of_pow_le_pow_left₀ (by norm_num)
      (mul_nonneg (Real.rpow_nonneg hKc0 _) hP0) h4
  have hL : X ≤ X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹ := by
    calc X = X ^ (1 - (4:ℝ)⁻¹) * X ^ (4:ℝ)⁻¹ := by
          rw [← Real.rpow_add' hX0 (by norm_num)]; norm_num
      _ ≤ X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hXN (by norm_num))
            (Real.rpow_nonneg hX0 _)
  have hW : X + H ≤ (1 + Kc ^ (4:ℝ)⁻¹) * (X ^ (1 - (4:ℝ)⁻¹) * N ^ (4:ℝ)⁻¹) := by
    rw [add_mul, one_mul]; linarith
  exact HA X _ (X + H) N K hX0 hY0 (by linarith) hXN hK hW hmain

/-- **thm:sharp, derivative case** (`s = 4`), directions in `Z - Z`:
`‖h‖₂ ≤ Cs ‖DF(q)h‖_{Y_K} + Cβ K^{-4} ‖h‖_{H⁴}`, `h = q₂ - q₁`. -/
theorem thm_sharp_H4_DF {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M1 M2 : MedH4, M.InZH4 μ r R → M1.InZH4 μ r R →
      M2.InZH4 μ r R → ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, (M2.q x - M1.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF M.q (fun x => M2.q x - M1.q x) k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(4:ℝ)) * Real.sqrt (diffData M1 M2).N4 := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_H4 (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M1 M2 hZ _ _ K hK => ?_⟩
  have h := H M M hZ hZ (diffData M1 M2) (M2.qc.sub M1.qc)
    (fun t ht => by simp [diffData, M1.h0 t ht, M2.h0 t ht]) (diffData_one M1 M2).2 K hK
  simp only [← DF_eq_Udat] at h
  exact h

/-- **thm:sharp, two-point case** (`s = 4`):
`‖q̃ - q‖₂ ≤ Cs ‖F(q̃) - F(q)‖_{Y_K} + Cβ K^{-4} ‖q̃ - q‖_{H⁴}`. -/
theorem thm_sharp_H4_diff {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M' : MedH4, M.InZH4 μ r R → M'.InZH4 μ r R →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(4:ℝ)) * Real.sqrt (diffData M M').N4 := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_H4 (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M' hZ hZ' K hK => ?_⟩
  have hZ1 : M.InZ μ (Qr r R) := MedH4.InZH4.toInZ M hZ
  have hZ1' : M'.InZ μ (Qr r R) := MedH4.InZH4.toInZ M' hZ'
  have h := H M M' hZ hZ' (diffData M M') (M'.qc.sub M.qc)
    (fun t ht => by simp [diffData, M.h0 t ht, M'.h0 t ht]) (diffData_one M M').2 K hK
  have e : ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q (diffData M M').h0 k‖ ^ 2 / k ^ 2 =
      ∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2 := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le hK] at hk
    have hk0 : k ≠ 0 := by linarith [hk.1]
    simp only [Fdat_sub_eq_Udat hZ1 hZ1' hk0]
    rfl
  rw [e] at h
  exact h

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_sharp_H4
#print axioms PaperVerify.IM2.thm_sharp_H4_DF
#print axioms PaperVerify.IM2.thm_sharp_H4_diff
