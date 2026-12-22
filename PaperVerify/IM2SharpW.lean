import PaperVerify.IM2ClassW
import PaperVerify.IM2SharpG

/-! # integer `s ≥ 4` (weak top derivative) — thm:sharp and cor:rem on the class `s = p + 4`

Generated from `IM2SharpG.lean`; the interpolation inequality is `interp_W`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- **thm:sharp** (`s = p + 4`), for the two-media data `Udat`. -/
theorem thm_sharp_W {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (r : RefW p) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M' : MedW p, M.InZW μ r R → M'.InZW μ r R →
      ∀ D : TowW p, Continuous (D.D 0) → (∀ t, t ∉ Ioo (0:ℝ) 1 → D.D 0 t = 0) →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, D.D 0 x ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Udat M.q M'.q (D.D 0) k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-((p:ℝ) + 4)) * Real.sqrt D.nsq := by
  have hQ : 0 ≤ QrW r R := by unfold QrW; positivity
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨Ci, hCi, HI⟩ := interp_W p
  obtain ⟨C1, C2, C3, h1, h2, h3, HP⟩ := sharp_phys hμ hQ
  obtain ⟨Cs, Cβ, hCs, hCβ, HA⟩ := sharp_absorb_sq (s := (p:ℝ) + 4) (by linarith) h1 h2 h3
    (c4 := Ci + 1) (by linarith)
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M' hZ hZ' D hc h0 K hK => ?_⟩
  have hZ1 : M.InZ μ (QrW r R) := MedW.InZW.toInZ M hZ
  have hZ1' : M'.InZ μ (QrW r R) := MedW.InZW.toInZ M' hZ'
  have hmain := HP M.toMed M'.toMed hZ1 hZ1' (D.D 0) (D.D 1) hc h0 (D.cD 1 (by omega)) (D.dD 0 (by omega)) K hK
  have hI := HI D
  rw [one_div] at hI
  have hXB : (∫ x in (0:ℝ)..1, D.D 0 x ^ 2) + (∫ x in (0:ℝ)..1, D.D (p + 4) x ^ 2) ≤ D.nsq :=
    TowW.XB_le D
  have hX0 : 0 ≤ ∫ x in (0:ℝ)..1, D.D 0 x ^ 2 := int_sq_nonneg _
  have hH0 : 0 ≤ ∫ x in (0:ℝ)..1, D.D 1 x ^ 2 := int_sq_nonneg _
  have hB0 : 0 ≤ (∫ x in (0:ℝ)..1, D.D (p + 4) x ^ 2) := int_sq_nonneg _
  have hY0 : 0 ≤ ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q (D.D 0) k‖ ^ 2 / k ^ 2 :=
    intervalIntegral.integral_nonneg hK fun k _ => by positivity
  generalize (∫ x in (0:ℝ)..1, D.D 0 x ^ 2) = X at hmain hI hXB hX0 ⊢
  generalize (∫ x in (0:ℝ)..1, D.D 1 x ^ 2) = H at hmain hI hH0
  generalize (∫ x in (0:ℝ)..1, D.D (p + 4) x ^ 2) = B at hI hXB hB0
  generalize D.nsq = N at hXB ⊢
  have hθ0 : 0 < ((p:ℝ) + 4)⁻¹ := by positivity
  have hXN : X ≤ N := by linarith
  have hD : H ≤ Ci * (X ^ (1 - ((p:ℝ) + 4)⁻¹) * N ^ ((p:ℝ) + 4)⁻¹) := by
    calc H ≤ Ci * X ^ (1 - ((p:ℝ) + 4)⁻¹) * (X + B) ^ ((p:ℝ) + 4)⁻¹ := hI
      _ ≤ Ci * X ^ (1 - ((p:ℝ) + 4)⁻¹) * N ^ ((p:ℝ) + 4)⁻¹ := by gcongr
      _ = _ := by ring
  have hL : X ≤ X ^ (1 - ((p:ℝ) + 4)⁻¹) * N ^ ((p:ℝ) + 4)⁻¹ := by
    calc X = X ^ (1 - ((p:ℝ) + 4)⁻¹) * X ^ ((p:ℝ) + 4)⁻¹ := by
          rw [← Real.rpow_add' hX0 (by norm_num)]; norm_num
      _ ≤ X ^ (1 - ((p:ℝ) + 4)⁻¹) * N ^ ((p:ℝ) + 4)⁻¹ := by gcongr
  have hW : X + H ≤ (Ci + 1) * (X ^ (1 - ((p:ℝ) + 4)⁻¹) * N ^ ((p:ℝ) + 4)⁻¹) := by linarith
  exact HA X _ (X + H) N K hX0 hY0 (by linarith) hXN hK hW hmain

/-- **thm:sharp, derivative case** (`s = p + 4`), direction `q̃ - q` with `q, q̃ ∈ Z`. -/
theorem thm_sharp_W_DF {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (r : RefW p) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ v M M' : MedW p, v.InZW μ r R → M.InZW μ r R →
      M'.InZW μ r R → ∀ K : ℝ, 1 ≤ K →
      L2d M'.toMed M.toMed ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF v.q (fun x => M'.q x - M.q x) k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-((p:ℝ) + 4)) * Real.sqrt (diffNW M M') := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_W (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun v M M' hv hZ hZ' K hK => ?_⟩
  have hd0 := subD0W M M'
  have h := H v v hv hv (TowW.sub M.T M'.T) (by rw [hd0]; exact M'.qc.sub M.qc)
    (fun t ht => by rw [hd0]; show M'.q t - M.q t = 0; rw [M.h0 t ht, M'.h0 t ht, sub_zero]) K hK
  simp only [← DF_eq_Udat] at h
  rw [hd0] at h
  exact h

/-- **thm:sharp, two-point case** (`s = p + 4`). -/
theorem thm_sharp_W_diff {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (r : RefW p) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M M' : MedW p, M.InZW μ r R → M'.InZW μ r R →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, (M'.q x - M.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-((p:ℝ) + 4)) * Real.sqrt (diffNW M M') := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_W (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M M' hZ hZ' K hK => ?_⟩
  have hZ1 : M.InZ μ (QrW r R) := MedW.InZW.toInZ M hZ
  have hZ1' : M'.InZ μ (QrW r R) := MedW.InZW.toInZ M' hZ'
  have hd0 := subD0W M M'
  have h := H M M' hZ hZ' (TowW.sub M.T M'.T) (by rw [hd0]; exact M'.qc.sub M.qc)
    (fun t ht => by rw [hd0]; show M'.q t - M.q t = 0; rw [M.h0 t ht, M'.h0 t ht, sub_zero]) K hK
  rw [hd0] at h
  have e : ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q (fun x => M'.q x - M.q x) k‖ ^ 2 / k ^ 2 =
      ∫ k in (1:ℝ)..K, ‖Fdat M'.q k - Fdat M.q k‖ ^ 2 / k ^ 2 := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le hK] at hk
    have hk0 : k ≠ 0 := by linarith [hk.1]
    simp only [Fdat_sub_eq_Udat hZ1 hZ1' hk0]
  rw [e] at h
  exact h

/-- **thm:rem** on the class `s = p + 4`. -/
theorem thm_rem_W {p : ℕ} {μ R : ℝ} {r : RefW p} (M M' : MedW p)
    (hZ : M.InZW μ r R) (hZ' : M'.InZW μ r R) (K : ℝ) :
    ∫ k in Ioc 0 K, omg k * ‖Rem M.toMed M'.toMed k‖ ^ 2 ≤ cRem μ (QrW r R) *
      (((∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) + ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2) *
        ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) :=
  (thm_rem M.toMed M'.toMed (MedW.InZW.toInZ M hZ) (MedW.InZW.toInZ M' hZ') K).2

/-- **cor:rem** on the class `s = p + 4`, exponent `κ = 2 - 1/s`. -/
theorem cor_rem_W {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (r : RefW p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M M' : MedW p, M.InZW μ r R → M'.InZW μ r R → ∀ K : ℝ,
      ∫ k in Ioc 0 K, omg k * ‖Rem M.toMed M'.toMed k‖ ^ 2 ≤
        A * (∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) ^ (2 - 1 / ((p:ℝ) + 4)) := by
  obtain ⟨Ci, hCi, HI⟩ := interp_W p
  set Q := QrW r R
  set θ : ℝ := 1 / ((p:ℝ) + 4)
  set Nb := 4 * (2 * R ^ 2 + 2 * r.nsq)
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hθ0 : 0 < θ := by positivity
  have hQ : 0 ≤ Q := by simp only [Q]; unfold QrW; positivity
  have hNb : 0 ≤ Nb := by have := r.nsq_nonneg; positivity
  refine ⟨max 0 (cRem μ Q * ((Ci + 1) * Nb ^ θ)), le_max_left _ _, fun M M' hZ hZ' K => ?_⟩
  have hC : 0 ≤ cRem μ Q := by
    have hZ1 : M.InZ μ Q := MedW.InZW.toInZ M hZ
    have hZ1' : M'.InZ μ Q := MedW.InZW.toInZ M' hZ'
    obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hNn⟩ := consts_nonneg hZ1 hZ1'
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hc0 : 0 < c0 μ Q := lt_min hμ (by positivity)
    unfold cRem cLow cSmall cLarge; positivity
  have hmain := thm_rem_W M M' hZ hZ' K
  set D := TowW.sub M.T M'.T
  have hI := HI D
  have hd0 : D.D 0 = fun x => M'.q x - M.q x := subD0W M M'
  have hd1 : D.D 1 = fun x => M'.q1 x - M.q1 x := subD1W M M'
  have e0 : ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2 = ∫ x in (0:ℝ)..1, D.D 0 x ^ 2 :=
    by rw [hd0]; exact (intervalIntegral.integral_of_le zero_le_one).symm
  have e1 : ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2 = ∫ x in (0:ℝ)..1, D.D 1 x ^ 2 :=
    by rw [hd1]; exact (intervalIntegral.integral_of_le zero_le_one).symm
  rw [e0, e1] at hmain; rw [e0]
  set L2 := ∫ x in (0:ℝ)..1, D.D 0 x ^ 2
  set D2 := ∫ x in (0:ℝ)..1, D.D 1 x ^ 2
  set B := (∫ x in (0:ℝ)..1, D.D (p + 4) x ^ 2)
  have hL0 : 0 ≤ L2 := int_sq_nonneg _
  have hD0 : 0 ≤ D2 := int_sq_nonneg _
  have hB0 : 0 ≤ B := int_sq_nonneg _
  have hLB : L2 + B ≤ Nb := by
    have a := diffNW_le M M'
    have b := M.nsq_le r
    have b' := M'.nsq_le r
    have c := hZ.dist
    have c' := hZ'.dist
    have : L2 + B ≤ diffNW M M' := TowW.XB_le D
    simp only [Nb]; linarith
  have hLθ : L2 ^ θ ≤ Nb ^ θ := Real.rpow_le_rpow hL0 (by linarith) hθ0.le
  have hD : D2 ≤ Ci * Nb ^ θ * L2 ^ (1 - θ) := by
    calc D2 ≤ Ci * L2 ^ (1 - θ) * (L2 + B) ^ θ := hI
      _ ≤ Ci * L2 ^ (1 - θ) * Nb ^ θ := by
          gcongr
      _ = _ := by ring
  have hL : L2 ≤ Nb ^ θ * L2 ^ (1 - θ) := by
    calc L2 = L2 ^ θ * L2 ^ (1 - θ) := by
          rw [← Real.rpow_add' hL0 (by norm_num)]; norm_num
      _ ≤ Nb ^ θ * L2 ^ (1 - θ) := by gcongr
  have hpow : L2 ^ (1 - θ) * L2 = L2 ^ (2 - θ) := by
    have hθ1 : θ < 1 := by simp only [θ]; rw [div_lt_one (by linarith)]; linarith
    rw [← Real.rpow_add_one' hL0 (by intro h; linarith)]; ring_nf
  refine hmain.trans ?_
  calc cRem μ Q * ((L2 + D2) * L2)
      ≤ cRem μ Q * (((Ci + 1) * Nb ^ θ * L2 ^ (1 - θ)) * L2) := by
        gcongr; linarith
    _ = cRem μ Q * ((Ci + 1) * Nb ^ θ) * (L2 ^ (1 - θ) * L2) := by ring
    _ = cRem μ Q * ((Ci + 1) * Nb ^ θ) * L2 ^ (2 - θ) := by rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0 _)

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_sharp_W_DF
#print axioms PaperVerify.IM2.thm_sharp_W_diff
#print axioms PaperVerify.IM2.cor_rem_W
