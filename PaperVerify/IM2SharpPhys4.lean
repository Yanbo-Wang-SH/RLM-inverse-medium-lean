import PaperVerify.IM2SharpPhys3

/-! # thm:sharp — the squared estimate, uniformly on the class

`sharp_phys`: for media `M, M'` in `InZ μ Q` and `h` continuous on `ℝ`, zero outside `(0,1)`,
with derivative `h₁` on `(0,1)` continuous on `[0,1]`, and `K ≥ 1`,
`‖h‖² ≤ C₁ ∫_1^K |Udat|²/k² + (C₂/K) ‖h‖² + (C₃/K²) (‖h‖² + ‖h'‖²)`,
`C₁, C₂, C₃` depending only on `(μ, Q)`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.RLM.Med (Abar Nbar Cmbar Ebar Lbar Thbar Nbar_pos Abar_nonneg')

theorem sharp_phys {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    ∃ C1 C2 C3 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧ ∀ M M' : Med, M.InZ μ Q → M'.InZ μ Q →
      ∀ h h1 : ℝ → ℝ, Continuous h → (∀ t, t ∉ Ioo (0:ℝ) 1 → h t = 0) →
      ContinuousOn h1 (Icc 0 1) → (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h (h1 x) x) →
      ∀ K : ℝ, 1 ≤ K →
      ∫ x in (0:ℝ)..1, h x ^ 2 ≤
        C1 * (∫ k in (1:ℝ)..K, ‖Udat M.q M'.q h k‖ ^ 2 / k ^ 2) +
        C2 / K * (∫ x in (0:ℝ)..1, h x ^ 2) +
        C3 / K ^ 2 * ((∫ x in (0:ℝ)..1, h x ^ 2) + ∫ x in (0:ℝ)..1, h1 x ^ 2) := by
  have hN : 0 < Nbar Q := Nbar_pos hQ
  have hA0 : 0 ≤ Abar μ Q := Abar_nonneg' hμ hQ
  have hΛ : 0 < Lbar μ Q := by unfold Lbar Thbar; positivity
  obtain ⟨l0, hl0, hl1, hcore⟩ := sharp_core hN hΛ
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hpos : 0 < (1 - l0) * Real.pi := mul_pos (by linarith) Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Nbar Q * (Abar μ Q * Cmbar μ Q) * (Cmbar μ Q + 1) := ⟨_, rfl⟩
  obtain ⟨E, hE, hE0⟩ : ∃ E : ℝ, E = Real.exp (4 * Lbar μ Q * Nbar Q) ∧ 0 < E :=
    ⟨_, rfl, Real.exp_pos _⟩
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = Ebar μ Q / μ := ⟨_, rfl⟩
  obtain ⟨c3, hc3, hc30⟩ : ∃ c3 : ℝ, c3 = 2 / Real.sqrt μ * ((1 / μ) ^ 2 + (D1bar μ Q / μ ^ 2) ^ 2)
      ∧ 0 ≤ c3 := ⟨_, rfl, by positivity⟩
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, (1 - l0) * Real.pi * κ = 2 * Nbar Q ^ 3 * E ∧ 0 ≤ κ :=
    ⟨2 * Nbar Q ^ 3 * E / ((1 - l0) * Real.pi), by field_simp, by positivity⟩
  refine ⟨κ * ρ0 ^ 2, κ * (2 * c ^ 2 * (1 / μ)), κ * (Real.pi / 2 * c3), by positivity,
    by positivity, mul_nonneg hκ0 (mul_nonneg (by positivity) hc30), ?_⟩
  intro M M' hZ hZ' h h1 hh hh0 hh1 hd K hK
  have hK0 : 0 < K := by linarith
  have hT := hZ.T1_le
  have hT' := hZ'.T1_le
  have hmain := hcore (meanClock M M').S (gtw M M' h) (gtw1 M M' h h1) (Ltw M M' (Nbar Q))
    (psi2 M M' (Nbar Q)) c (meanClock M M').S_pos (meanS_le M M' hT hT')
    (gtw_continuous M M' hh) (fun τ hτ => gtw_zero M M' hh0 hτ)
    (measurable_Ltw M M' hA0 hZ.Vg_le hZ'.Vg_le)
    (fun τ θ => (abs_Ltw_le M M' hA0 hZ.Vg_le hZ'.Vg_le hT hT' τ θ).trans
      (by unfold Lbar Thbar; linarith))
    (fun k τ _ => psi2_rep M M' hA0 hZ.Vg_le hZ'.Vg_le hT hT' k τ)
    (gtw1_continuousOn M M' hh hh1) (fun τ hτ => hasDerivAt_gtw M M' hd hτ)
    (fun k hk τ hτ => by rw [hc]; exact psi2_sub_le M M' hZ hZ' hT hT' hk hτ)
    (fun k hk => integrableOn_gpsi2 M M' hT hT' hh (ne_of_gt (by linarith))) K hK
  rw [← hE] at hmain
  have ha := int_h_sq_le hZ hZ' hh
  have hb := band_le M M' hZ hZ' hh hK
  have hcc := int_abs_g_sq_le hZ hZ' hh
  have hdd := int_g1_sq_le hZ hZ' hh hh1
  rw [← hρ0] at hb
  -- abbreviations
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∫ x in (0:ℝ)..1, h x ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∫ x in (0:ℝ)..1, h1 x ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q h k‖ ^ 2 / k ^ 2 := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ, G2 = ∫ s in (0:ℝ)..(meanClock M M').S, gtw M M' h s ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ k in (1:ℝ)..K, ‖∫ s in Ioc 0 (meanClock M M').S,
      (gtw M M' h s : ℂ) * psi2 M M' (Nbar Q) k s‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = ∫ s in (0:ℝ)..(meanClock M M').S, |gtw M M' h s| := ⟨_, rfl⟩
  obtain ⟨G12, hG12⟩ : ∃ G12 : ℝ,
      G12 = ∫ s in (0:ℝ)..(meanClock M M').S, gtw1 M M' h h1 s ^ 2 := ⟨_, rfl⟩
  rw [← hX, ← hG2] at ha
  rw [← hB, ← hY] at hb
  rw [← hA1, ← hX] at hcc
  rw [← hG12, ← hH, ← hX] at hdd
  rw [← hG2, ← hB, ← hA1, ← hG12] at hmain
  rw [← hX, ← hH, ← hY]
  have hX0 : 0 ≤ X := by rw [hX]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hH0 : 0 ≤ H := by rw [hH]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hd3 : G12 ≤ c3 * (X + H) := by
    refine hdd.trans ?_
    rw [hc3]
    have t1 : 0 ≤ (1 / μ) ^ 2 * X := by positivity
    have t2 : 0 ≤ (D1bar μ Q / μ ^ 2) ^ 2 * H := by positivity
    have t3 : 0 ≤ 2 / Real.sqrt μ := by positivity
    have : (1 / μ) ^ 2 * H + (D1bar μ Q / μ ^ 2) ^ 2 * X ≤
        ((1 / μ) ^ 2 + (D1bar μ Q / μ ^ 2) ^ 2) * (X + H) := by nlinarith
    calc 2 / Real.sqrt μ * ((1 / μ) ^ 2 * H + (D1bar μ Q / μ ^ 2) ^ 2 * X)
        ≤ 2 / Real.sqrt μ * (((1 / μ) ^ 2 + (D1bar μ Q / μ ^ 2) ^ 2) * (X + H)) :=
          mul_le_mul_of_nonneg_left this t3
      _ = _ := by ring
  have r1 : 2 * c ^ 2 * A1 ^ 2 / K ≤ 2 * c ^ 2 * (1 / μ * X) / K :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcc (by positivity)) hK0.le
  have r2 : Real.pi / (2 * K ^ 2) * G12 ≤ Real.pi / (2 * K ^ 2) * (c3 * (X + H)) :=
    mul_le_mul_of_nonneg_left hd3 (by positivity)
  have r3 : (1 - l0) * Real.pi * G2 ≤ 2 * E * (ρ0 ^ 2 * Y +
      (2 * c ^ 2 * (1 / μ * X) / K + Real.pi / (2 * K ^ 2) * (c3 * (X + H)))) :=
    hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hb (add_le_add r1 r2)) (by positivity))
  have hN3 : 0 ≤ Nbar Q ^ 3 := by positivity
  have key : (1 - l0) * Real.pi * X ≤ (1 - l0) * Real.pi * (κ * ρ0 ^ 2 * Y +
      κ * (2 * c ^ 2 * (1 / μ)) / K * X + κ * (Real.pi / 2 * c3) / K ^ 2 * (X + H)) := by
    calc (1 - l0) * Real.pi * X ≤ (1 - l0) * Real.pi * (Nbar Q ^ 3 * G2) :=
          mul_le_mul_of_nonneg_left ha hpos.le
      _ = Nbar Q ^ 3 * ((1 - l0) * Real.pi * G2) := by ring
      _ ≤ Nbar Q ^ 3 * (2 * E * (ρ0 ^ 2 * Y +
            (2 * c ^ 2 * (1 / μ * X) / K + Real.pi / (2 * K ^ 2) * (c3 * (X + H))))) :=
          mul_le_mul_of_nonneg_left r3 hN3
      _ = (2 * Nbar Q ^ 3 * E) * (ρ0 ^ 2 * Y +
            (2 * c ^ 2 * (1 / μ * X) / K + Real.pi / (2 * K ^ 2) * (c3 * (X + H)))) := by ring
      _ = ((1 - l0) * Real.pi * κ) * (ρ0 ^ 2 * Y +
            (2 * c ^ 2 * (1 / μ * X) / K + Real.pi / (2 * K ^ 2) * (c3 * (X + H)))) := by rw [hκ]
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hpos

end PaperVerify.IM2

#print axioms PaperVerify.IM2.sharp_phys
