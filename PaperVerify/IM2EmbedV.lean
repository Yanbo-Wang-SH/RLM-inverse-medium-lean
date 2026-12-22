import PaperVerify.IM2MinimizerV
import PaperVerify.IM2RemLowerGI

/-! # non-integer `s > 4` — the class with continuous top derivative inside the
weak class, and thm:bandlower, thm:remlower on the weak class

A tower with continuous top derivative (`TowG`) is a tower of the weak class (`TowV`) with the
same norm.  The examples of thm:bandlower and thm:remlower are smooth, so the two statements
transfer to the weak class. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

variable {p : ℕ} {σ : ℝ}

/-- a tower with continuous top derivative as a tower of the weak class -/
noncomputable def TowG.toV (T : TowG p σ) : TowV p σ where
  D := T.D
  dD := fun j hj => T.dD j (by omega)
  wTop := WDer.of_hasDerivAt (T.cD (p + 3) (by omega)) (T.dD (p + 3) (by omega))
    (T.cTop.intervalIntegrable 0 1)
  cD := fun j hj => T.cD j (by omega)
  mTop := T.cTop.measurable
  iTop := T.cTop.intervalIntegrable 0 1
  iTop2 := (psq T.cTop.continuousOn).intervalIntegrable_of_Icc zero_le_one
  fin := T.fin

lemma TowG.toV_nsq (T : TowG p σ) : T.toV.nsq = T.nsq := rfl

/-- a medium of the class with continuous top derivative as a medium of the weak class -/
noncomputable def MedG.toV (M : MedG p σ) : MedV p σ where
  toMed := M.toMed
  T := M.T.toV
  e0 := M.e0
  e1 := M.e1
  e2 := M.e2
  e3 := M.e3

lemma MedG.toV_mem {μ R : ℝ} {r : RefG p σ} {M : MedG p σ} (h : M.InZG μ r R) :
    M.toV.InZV μ (TowG.toV r) R := ⟨h.hμ, h.lb, h.dist⟩

lemma diffNV_toV (M M' : MedG p σ) : diffNV M.toV M'.toV = diffNG M M' := rfl

/-- **thm:bandlower** on the weak class `s = p + 4 + σ` (data difference) -/
theorem thm_bandlower_V {μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedV p σ,
      M.InZV μ (TowG.toV (tow0G p σ)) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ S) →
      L2d M.toMed (med0G p σ hμ hμ1.le).toMed ≤
        Cs * S + ε K / (K ^ σ * K ^ (p + 4)) *
          Real.sqrt (diffNV (med0G p σ hμ hμ1.le).toV M) := by
  rintro ⟨Cs, ε, hε, H⟩
  exact thm_bandlower_G (p := p) hσ0 hσ1 hμ hμ1 hR
    ⟨Cs, ε, hε, fun K hK M hZ S hS => H K hK M.toV (MedG.toV_mem hZ) S hS⟩

/-- **thm:bandlower** on the weak class `s = p + 4 + σ` (derivative `DF(0)h`) -/
theorem thm_bandlower_V_DF {μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedV p σ,
      M.InZV μ (TowG.toV (tow0G p σ)) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ S) →
      L2d M.toMed (med0G p σ hμ hμ1.le).toMed ≤
        Cs * S + ε K / (K ^ σ * K ^ (p + 4)) *
          Real.sqrt (diffNV (med0G p σ hμ hμ1.le).toV M) := by
  rintro ⟨Cs, ε, hε, H⟩
  exact thm_bandlower_G_DF (p := p) hσ0 hσ1 hμ hμ1 hR
    ⟨Cs, ε, hε, fun K hK M hZ S hS => H K hK M.toV (MedG.toV_mem hZ) S hS⟩

/-- **thm:remlower** on the weak class `s = p + 4 + σ` -/
theorem thm_remlower_V {μ R lam : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) (hlam : 2 - 1 / ((p:ℝ) + 4 + σ) < lam) :
    ¬ ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K → ∀ M : MedV p σ, M.InZV μ (TowG.toV (tow0G p σ)) R →
      Yn K (Rem (med0G p σ hμ hμ1.le).toMed M.toMed) ≤
        C * L2d M.toMed (med0G p σ hμ hμ1.le).toMed ^ lam := by
  rintro ⟨C, H⟩
  exact thm_remlower_G (p := p) hσ0 hσ1 hμ hμ1 hR hlam
    ⟨C, fun K hK M hZ => H K hK M.toV (MedG.toV_mem hZ)⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_bandlower_V
#print axioms PaperVerify.IM2.thm_bandlower_V_DF
#print axioms PaperVerify.IM2.thm_remlower_V
