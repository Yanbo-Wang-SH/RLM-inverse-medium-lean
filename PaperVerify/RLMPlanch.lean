import PaperVerify.RLMFourier
import PaperVerify.PlanchFull

/-! # lem:planch — the transformation-operator form

For two potentials `V₁, V₂` (`|V_i| ≤ A`), `ψ_i(τ,k) = e^{ikτ} m̃_i(τ)` and travel times
`τ₁, τ₂ : (a,b) → [0,T]` with `(τ₁+τ₂)' ≥ m > 0`,
`∫_ℝ |∫_a^b g(s) ψ₁(τ₁(s),k) ψ₂(τ₂(s),k) ds|² dk ≤ C (‖g‖₂² + ‖g‖₁²)` with explicit `C`
(the four terms `J₁–J₄` of the paper; `Θ = A T e^{AT²}/2`). -/

open MeasureTheory Set
open scoped Real

namespace PaperVerify.TransOp

variable {V : ℝ → ℝ} {T A : ℝ}

/-- `ψ = e^{ikτ} + ∫_ℝ e^{ikσ} gK(τ,σ) dσ` (the cut-off kernel). -/
lemma psi_gK (k : ℝ) {τ : ℝ} (hτ : τ ≤ T) :
    Complex.exp (Complex.I * k * τ) * mt V T k τ = Complex.exp (Complex.I * k * τ) +
      ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * (gK V T τ σ : ℂ) := by
  rw [psi_K k hτ]
  congr 1
  rw [← integral_indicator measurableSet_Ioc]
  congr 1; funext σ
  by_cases h : σ ∈ Ioc τ (2 * T - τ)
  · simp only [indicator_of_mem h, gK]; ring
  · simp [indicator_of_notMem h, gK]

lemma gK_zero_of {τ σ : ℝ} (hτ0 : 0 ≤ τ) (hσ : σ ∉ Icc 0 (0 + 2 * T)) : gK V T τ σ = 0 := by
  unfold gK
  refine indicator_of_notMem (fun h => hσ ⟨by linarith [h.1], by linarith [h.2]⟩) _

/-- **lem:planch** (transformation-operator form). -/
theorem lem_planch_TO {V₁ V₂ : ℝ → ℝ} (hA0 : 0 ≤ A) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    (hA₁ : ∀ t, |V₁ t| ≤ A) (hA₂ : ∀ t, |V₂ t| ≤ A) (hT : 0 ≤ T)
    {a b m : ℝ} (hm : 0 < m) {τ₁ τ₂ φ' : ℝ → ℝ} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    (hr₁ : ∀ s ∈ Ioo a b, 0 ≤ τ₁ s ∧ τ₁ s ≤ T) (hr₂ : ∀ s ∈ Ioo a b, 0 ≤ τ₂ s ∧ τ₂ s ≤ T)
    (hφ : ∀ s ∈ Ioo a b, HasDerivAt (fun s => τ₁ s + τ₂ s) (φ' s) s)
    (hm' : ∀ s ∈ Ioo a b, m ≤ φ' s)
    {g : ℝ → ℂ} (hg1 : IntegrableOn g (Ioo a b))
    (hg2 : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioo a b)) :
    Integrable (fun k : ℝ => ‖∫ s in Ioo a b, g s *
        ((Complex.exp (Complex.I * k * τ₁ s) * mt V₁ T k (τ₁ s)) *
         (Complex.exp (Complex.I * k * τ₂ s) * mt V₂ T k (τ₂ s)))‖ ^ 2) ∧
    ∫ k : ℝ, ‖∫ s in Ioo a b, g s *
        ((Complex.exp (Complex.I * k * τ₁ s) * mt V₁ T k (τ₁ s)) *
         (Complex.exp (Complex.I * k * τ₂ s) * mt V₂ T k (τ₂ s)))‖ ^ 2
      ≤ 4 * (2 * π / m * (∫ s in Ioo a b, ‖g s‖ ^ 2) +
          2 * ((∫ s in Ioo a b, ‖g s‖) ^ 2 *
            (2 * π * (2 * T * (A * T * Real.exp (A * T ^ 2) / 2) ^ 2))) +
          (∫ s in Ioo a b, ‖g s‖) ^ 2 * ((2 * T * (A * T * Real.exp (A * T ^ 2) / 2)) ^ 2 *
            (2 * π * (2 * T * (A * T * Real.exp (A * T ^ 2) / 2) ^ 2)))) := by
  set S := Ioo a b
  set Θ := A * T * Real.exp (A * T ^ 2) / 2
  have hΘ : 0 ≤ Θ := by positivity
  set K₁ : ℝ → ℝ → ℂ := fun s σ => if s ∈ S then (gK V₁ T (τ₁ s) σ : ℂ) else 0
  set K₂ : ℝ → ℝ → ℂ := fun s σ => if s ∈ S then (gK V₂ T (τ₂ s) σ : ℂ) else 0
  have hKm : ∀ {V : ℝ → ℝ} {τ : ℝ → ℝ}, Measurable V → (∀ t, |V t| ≤ A) → Measurable τ →
      Measurable (Function.uncurry fun s σ => if s ∈ S then (gK V T (τ s) σ : ℂ) else 0) := by
    intro V τ hV hA hτ
    refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
    exact Complex.measurable_ofReal.comp ((measurable_gK2 hA0 hV hA).comp
      ((hτ.comp measurable_fst).prodMk measurable_snd))
  have hKs : ∀ {V : ℝ → ℝ} {τ : ℝ → ℝ}, (∀ s ∈ S, 0 ≤ τ s ∧ τ s ≤ T) → ∀ s σ,
      σ ∉ Icc 0 (0 + 2 * T) → (if s ∈ S then (gK V T (τ s) σ : ℂ) else 0) = 0 := by
    intro V τ hr s σ hσ
    split_ifs with hs
    · rw [gK_zero_of (hr s hs).1 hσ]; simp
    · rfl
  have hKb : ∀ {V : ℝ → ℝ} {τ : ℝ → ℝ}, Measurable V → (∀ t, |V t| ≤ A) →
      (∀ s ∈ S, 0 ≤ τ s ∧ τ s ≤ T) → ∀ s σ, ‖(if s ∈ S then (gK V T (τ s) σ : ℂ) else 0)‖ ≤ Θ := by
    intro V τ hV hA hr s σ
    split_ifs with hs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_gK_le hA0 hV hA (hr s hs).1 (hr s hs).2 σ
    · simpa using hΘ
  have h4 := PaperVerify.PlanchVar.planch_four (c := 0) (ℓ := 2 * T) hm (by linarith) hΘ hτ₁ hτ₂ hφ hm'
    (hKm hV₁ hA₁ hτ₁) (hKm hV₂ hA₂ hτ₂) (hKs hr₁) (hKs hr₂) (hKb hV₁ hA₁ hr₁) (hKb hV₂ hA₂ hr₂)
    hg1 hg2
  have heq : (fun k : ℝ => ‖∫ s in Ioo a b, g s *
        ((Complex.exp (Complex.I * k * τ₁ s) * mt V₁ T k (τ₁ s)) *
         (Complex.exp (Complex.I * k * τ₂ s) * mt V₂ T k (τ₂ s)))‖ ^ 2) =
      fun k : ℝ => ‖∫ s in Ioo a b, g s *
        ((Complex.exp (Complex.I * k * τ₁ s) + ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₁ s σ) *
         (Complex.exp (Complex.I * k * τ₂ s) + ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₂ s σ))‖ ^ 2 := by
    funext k
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs' : s ∈ S := hs
    simp only [K₁, K₂, hs', ↓reduceIte]
    rw [psi_gK k (hr₁ s hs).2, psi_gK k (hr₂ s hs).2]
  rw [heq]; exact h4

end PaperVerify.TransOp
