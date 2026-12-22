import PaperVerify.IM2EmbedV

/-! # thm:sharp, derivative case with a general direction

`D = DF(q)h` for `q ∈ Z` and any `h ∈ H^s(0,1)` vanishing at the endpoints (a tower of the class
whose zeroth level is continuous on `ℝ` and vanishes outside `(0,1)`), as in the statement of
the paper; integer `s = p + 4` and non-integer `s = p + 4 + σ`.  For `s = 3 + σ` this is
`thm_sharp_Hs_DF`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- **thm:sharp, derivative case**, `s = p + 4`, general direction `h` -/
theorem thm_sharp_W_dir {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (r : RefW p) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M : MedW p, M.InZW μ r R →
      ∀ D : TowW p, Continuous (D.D 0) → (∀ t, t ∉ Ioo (0:ℝ) 1 → D.D 0 t = 0) →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, D.D 0 x ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF M.q (D.D 0) k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-((p:ℝ) + 4)) * Real.sqrt D.nsq := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_W (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M hZ D hc h0 K hK => ?_⟩
  have h := H M M hZ hZ D hc h0 K hK
  simp only [← DF_eq_Udat] at h
  exact h

/-- **thm:sharp, derivative case**, `s = p + 4 + σ`, general direction `h` -/
theorem thm_sharp_V_dir {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 ≤ σ) (hμ : 0 < μ) (r : RefV p σ) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ M : MedV p σ, M.InZV μ r R →
      ∀ D : TowV p σ, Continuous (D.D 0) → (∀ t, t ∉ Ioo (0:ℝ) 1 → D.D 0 t = 0) →
      ∀ K : ℝ, 1 ≤ K →
      Real.sqrt (∫ x in (0:ℝ)..1, D.D 0 x ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF M.q (D.D 0) k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-((p:ℝ) + 4 + σ)) * Real.sqrt D.nsq := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_V (R := R) hσ0 hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun M hZ D hc h0 K hK => ?_⟩
  have h := H M M hZ hZ D hc h0 K hK
  simp only [← DF_eq_Udat] at h
  exact h

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_sharp_W_dir
#print axioms PaperVerify.IM2.thm_sharp_V_dir
