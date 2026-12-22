import PaperVerify.IM2SharpTail

/-! # thm:sharp — the core estimate in the travel-time variable

`ls_core` (concentration + Volterra inverse, right-hand side the whole `L²` integral over
`|k| ≥ 1`) combined with the tail estimate `sharp_tail`:
`(1-λ₀) π ‖g‖² ≤ 2 e^{4ΛT₁} (∫_1^K |D|² + 2c²‖g‖₁²/K + π/(2K²)‖g'‖²)`.
Compare `ls_transformed`, where the tail is a pointwise `k^{-2}` bound and only gives `K^{-3/2}`.
Here `g` lives on `[0,S]` (`S` the mean travel time of the two media) with `S ≤ T₁`, `T₁` a
common bound for the travel times, and `ψ2` plays the role of the product `ψ ψ̃`.  `g` may have
a kink at `S` (nonzero one-sided derivative), as for `h ∈ H¹₀` with `h'(1) ≠ 0`. -/

open MeasureTheory Set Filter FourierTransform
open scoped Real

namespace PaperVerify.IM2

/-- **thm:sharp in the travel-time variable.** -/
theorem sharp_core {T1 Λ : ℝ} (hT1 : 0 < T1) (hΛ : 0 < Λ) :
    ∃ l0 : ℝ, 0 ≤ l0 ∧ l0 < 1 ∧
      ∀ (S : ℝ) (g g1 : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (ψ2 : ℝ → ℝ → ℂ) (c : ℝ), 0 < S → S ≤ T1 →
      Continuous g → (∀ τ, τ ∉ Ioo 0 S → g τ = 0) → Measurable (Function.uncurry L) →
      (∀ τ θ, |L τ θ| ≤ Λ) →
      (∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 k τ = Complex.exp (2 * Complex.I * k * τ) +
        ∫ θ in Ioc τ (2 * T1), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) →
      ContinuousOn g1 (Icc 0 S) → (∀ τ ∈ Ioo 0 S, HasDerivAt g (g1 τ) τ) →
      (∀ k : ℝ, 1 ≤ k → ∀ τ ∈ Ioc 0 S,
        ‖ψ2 k τ - Complex.exp (2 * Complex.I * k * τ)‖ ≤ c / k) →
      (∀ k : ℝ, 1 ≤ k → IntegrableOn (fun τ => (g τ : ℂ) * ψ2 k τ) (Ioc 0 S)) →
      ∀ K : ℝ, 1 ≤ K →
      (1 - l0) * π * ∫ τ in (0:ℝ)..S, g τ ^ 2 ≤
        2 * Real.exp (4 * Λ * T1) * ((∫ k in (1:ℝ)..K, ‖∫ τ in Ioc 0 S, (g τ : ℂ) * ψ2 k τ‖ ^ 2)
          + (2 * c ^ 2 * (∫ τ in (0:ℝ)..S, |g τ|) ^ 2 / K
            + π / (2 * K ^ 2) * ∫ τ in (0:ℝ)..S, g1 τ ^ 2)) := by
  obtain ⟨l0, hl0, hl1, hcore⟩ := RLM.ls_core hT1 hΛ
  refine ⟨l0, hl0, hl1,
    fun S g g1 L ψ2 c hS hST hgc hgz hLm hLb hsq hg1 hd hw hwi K hK => ?_⟩
  have hgz' : ∀ τ, τ ∉ Ioo 0 T1 → g τ = 0 := fun τ hτ =>
    hgz τ fun h => hτ ⟨h.1, h.2.trans_le hST⟩
  obtain ⟨hint, hmain⟩ := hcore g L ψ2 hgc hgz' hLm hLb hsq
  have hDeq : ∀ k : ℝ, ∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ =
      ∫ τ in Ioc 0 S, (g τ : ℂ) * ψ2 k τ := fun k =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hST) fun τ hτ => by
        rw [hgz τ fun h => hτ.2 ⟨h.1, h.2.le⟩]; simp
  have hg2 : ∫ τ in (0:ℝ)..T1, g τ ^ 2 = ∫ τ in (0:ℝ)..S, g τ ^ 2 := by
    have hc : Continuous fun τ => g τ ^ 2 := hgc.pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := S) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have h0 : ∫ τ in S..T1, g τ ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun τ hτ => ?_)]
      · simp
      · rw [uIcc_of_le hST] at hτ
        simp only
        rw [hgz τ (fun h => by linarith [h.2, hτ.1])]; norm_num
    rw [h0, add_zero]
  simp_rw [hDeq] at hint hmain
  rw [hg2] at hmain
  have htail' : ∫ k in Ici K, ‖∫ τ in Ioc 0 S, (g τ : ℂ) * ψ2 k τ‖ ^ 2 ≤
      2 * c ^ 2 * (∫ τ in (0:ℝ)..S, |g τ|) ^ 2 / K
        + π / (2 * K ^ 2) * ∫ τ in (0:ℝ)..S, g1 τ ^ 2 :=
    sharp_tail hS hgc hg1 hd (hgz 0 (by simp)) (hgz S (by simp)) hw hwi hint.integrableOn hK
  set D : ℝ → ℂ := fun k => ∫ τ in Ioc 0 S, (g τ : ℂ) * ψ2 k τ
  set f : ℝ → ℝ := fun k => ‖D k‖ ^ 2
  -- symmetry
  have hψ : ∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 (-k) τ = (starRingEnd ℂ) (ψ2 k τ) := by
    intro k τ hτ
    have e1 : (starRingEnd ℂ) (Complex.exp (2 * Complex.I * (k : ℂ) * (τ : ℂ))) =
        Complex.exp (2 * Complex.I * ((-k : ℝ) : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
    have e2 : ∀ θ : ℝ, (starRingEnd ℂ) ((L τ θ : ℂ) * Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ))) =
        (L τ θ : ℂ) * Complex.exp (2 * Complex.I * ((-k : ℝ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal, map_ofNat]
    rw [hsq (-k) τ hτ, hsq k τ hτ, map_add, ← integral_conj, e1]
    exact congrArg (HAdd.hAdd _) (integral_congr_ae (Eventually.of_forall fun θ => (e2 θ).symm))
  have hsym : ∀ k, f (-k) = f k := by
    intro k
    have : D (-k) = (starRingEnd ℂ) (D k) := by
      simp only [D]
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      simp only [hψ k τ ⟨hτ.1, hτ.2.trans hST⟩, map_mul, Complex.conj_ofReal]
    simp only [f, this, Complex.norm_conj]
  -- `∫_{|k| ≥ 1} f = 2 ∫_{k ≥ 1} f`
  have hset : (Ioo (-1:ℝ) 1)ᶜ = Iic (-1) ∪ Ici 1 := by
    ext k; simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
  have hdisj : Disjoint (Iic (-1:ℝ)) (Ici 1) := by
    rw [Set.disjoint_left]; intro k h1 h2; simp only [mem_Iic, mem_Ici] at h1 h2; linarith
  have hneg : ∫ k in Iic (-1:ℝ), f k = ∫ k in Ici (1:ℝ), f k := by
    have := integral_comp_neg_Iic (-1) f
    rw [neg_neg, ← integral_Ici_eq_integral_Ioi] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun k => (hsym k).symm)
  have h2 : ∫ k in (Ioo (-1:ℝ) 1)ᶜ, f k = 2 * ∫ k in Ici (1:ℝ), f k := by
    rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn, hneg]
    ring
  -- split at `K`
  have hsplit : ∫ k in Ici (1:ℝ), f k = (∫ k in (1:ℝ)..K, f k) + ∫ k in Ici K, f k := by
    rw [← Ico_union_Ici_eq_Ici hK, setIntegral_union (Set.disjoint_left.2 fun k h1 h2 =>
      by simp only [mem_Ico, mem_Ici] at h1 h2; linarith) measurableSet_Ici hint.integrableOn
      hint.integrableOn, intervalIntegral.integral_of_le hK, integral_Ico_eq_integral_Ioc]
  have hE := Real.exp_pos (4 * Λ * T1)
  calc (1 - l0) * π * ∫ τ in (0:ℝ)..S, g τ ^ 2
      ≤ Real.exp (4 * Λ * T1) * ∫ k in (Ioo (-1:ℝ) 1)ᶜ, f k := hmain
    _ = 2 * Real.exp (4 * Λ * T1) * ((∫ k in (1:ℝ)..K, f k) + ∫ k in Ici K, f k) := by
        rw [h2, hsplit]; ring
    _ ≤ _ := by gcongr

end PaperVerify.IM2

#print axioms PaperVerify.IM2.sharp_core
