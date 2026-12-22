import PaperVerify.RLMFourier

/-! # thm:global / thm:sharp, Step 1 — the product of two Jost solutions

For two integrable kernels `g`, `g'` (in the application `g = K(τ,·)`, `g' = K̃(τ̃,·)`),
`(e^{ikτ} + ∫ g e^{ikσ}) (e^{ikτ'} + ∫ g' e^{ikσ}) = e^{2ik r} + ∫ L₂(ϑ) e^{2ikϑ} dϑ`, `r = (τ+τ')/2`,
`L₂(ϑ) = 2 g'(2ϑ-τ) + 2 g(2ϑ-τ') + 2 ∫ g(σ) g'(2ϑ-σ) dσ`.
This is (eq:sq) with `τ` replaced by the mean travel time; `g = g'`, `τ = τ'` gives `sq_rep`.
In the concrete form both media use transformation operators on a common interval `[0,T]`
(`T` at least both travel times), so that `L₂` is supported in `r < ϑ ≤ 2T`. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.TransOp

/-- Quadratic term for two kernels: convolution. -/
lemma prod_quad {g g' : ℝ → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hgm' : Measurable g') (hg' : Integrable g') (k : ℝ) :
    (∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ)) *
      (∫ σ, (g' σ : ℂ) * Complex.exp (Complex.I * k * σ)) =
      ∫ x, ((∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
  have h1 : (∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ)) *
      (∫ σ, (g' σ : ℂ) * Complex.exp (Complex.I * k * σ)) =
      ∫ σ, ∫ x, (g σ : ℂ) * (g' (x - σ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← integral_mul_const]
    congr 1; funext σ
    rw [← integral_const_mul,
      ← integral_sub_right_eq_self (fun y : ℝ => (g σ : ℂ) * Complex.exp (Complex.I * k * σ) *
        ((g' y : ℂ) * Complex.exp (Complex.I * k * y))) σ]
    congr 1; funext x
    have e : Complex.I * (k : ℂ) * (x : ℂ) =
        Complex.I * k * σ + Complex.I * k * ((x - σ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.exp_add]; ring
  rw [h1]
  have hconv : Integrable (fun p : ℝ × ℝ => g p.2 * g' (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg'
  have hint : Integrable (Function.uncurry fun (σ x : ℝ) =>
      (g σ : ℂ) * (g' (x - σ) : ℂ) * Complex.exp (Complex.I * k * x)) (volume.prod volume) := by
    have hs := hconv.swap
    refine hs.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact (Complex.measurable_ofReal.comp (hgm.comp measurable_fst)).mul
          (Complex.measurable_ofReal.comp (hgm'.comp (measurable_snd.sub measurable_fst)))
      · fun_prop
    · simp only [Function.uncurry, Prod.fst_swap, Prod.snd_swap, Function.comp, Prod.swap]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_mul]
      have : ‖Complex.exp (Complex.I * k * p.2)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, mul_one]
  rw [integral_integral_swap hint]
  congr 1; funext x
  rw [integral_mul_const]
  congr 1
  rw [← integral_complex_ofReal]
  congr 1; funext σ; push_cast; ring

/-- The function `L₂(ϑ)` built from two kernels. -/
noncomputable def Lfun2 (g g' : ℝ → ℝ) (τ τ' θ : ℝ) : ℝ :=
  2 * g' (2 * θ - τ) + 2 * g (2 * θ - τ') + 2 * ∫ σ, g σ * g' (2 * θ - σ)

/-- **Product representation** (abstract form). -/
theorem prod_rep {g g' : ℝ → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hgm' : Measurable g') (hg' : Integrable g') (k τ τ' : ℝ) :
    (Complex.exp (Complex.I * k * τ) + ∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ)) *
      (Complex.exp (Complex.I * k * τ') + ∫ σ, (g' σ : ℂ) * Complex.exp (Complex.I * k * σ)) =
      Complex.exp (2 * Complex.I * k * ((τ + τ') / 2 : ℝ)) +
        ∫ θ, (Lfun2 g g' τ τ' θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
  have hc := sq_cross g' k τ
  have hc' := sq_cross g k τ'
  have hq := prod_quad hgm hg hgm' hg' k
  obtain ⟨F, hF⟩ : ∃ F : ℂ, F = ∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℂ, F' = ∫ σ, (g' σ : ℂ) * Complex.exp (Complex.I * k * σ) := ⟨_, rfl⟩
  rw [← hF'] at hc
  rw [← hF] at hc'
  rw [← hF, ← hF'] at hq ⊢
  have hsplit : (Complex.exp (Complex.I * k * τ) + F) * (Complex.exp (Complex.I * k * τ') + F') =
      Complex.exp (2 * Complex.I * k * ((τ + τ') / 2 : ℝ)) +
      (Complex.exp (Complex.I * k * τ) * F' + (Complex.exp (Complex.I * k * τ') * F + F * F')) := by
    rw [show 2 * Complex.I * (k : ℂ) * (((τ + τ') / 2 : ℝ) : ℂ) =
      Complex.I * k * τ + Complex.I * k * τ' by push_cast; ring, Complex.exp_add]
    ring
  rw [hsplit, hc, hc', hq]
  refine congrArg (Complex.exp (2 * Complex.I * k * ((τ + τ') / 2 : ℝ)) + ·) ?_
  have hconv : Integrable (fun p : ℝ × ℝ => g p.2 * g' (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg'
  have hconvx : Integrable (fun x => ∫ σ, g σ * g' (x - σ)) := hconv.integral_prod_left
  have hR : ∫ θ : ℝ, (Lfun2 g g' τ τ' θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) =
      (1 / 2 : ℝ) • ∫ x : ℝ, ((2 * g' (x - τ) + 2 * g (x - τ') +
        2 * ∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← (by norm_num : |(2:ℝ)⁻¹| = 1 / 2), ← Measure.integral_comp_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have e : (2 : ℂ) * Complex.I * k * θ = Complex.I * k * ((2 * θ : ℝ) : ℂ) := by push_cast; ring
    simp only [Lfun2]
    rw [e]
  have hA := int_mul_exp ((hg'.comp_sub_right τ).const_mul 2) k
  have hB := int_mul_exp ((hg.comp_sub_right τ').const_mul 2) k
  have hC := int_mul_exp (hconvx.const_mul 2) k
  have hBC : Integrable fun x : ℝ => ((2 * g (x - τ') : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) +
      ((2 * ∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := hB.add hC
  have hsp : (fun x : ℝ => ((2 * g' (x - τ) + 2 * g (x - τ') +
      2 * ∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x)) =
      fun x => ((2 * g' (x - τ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) +
      (((2 * g (x - τ') : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) +
      ((2 * ∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x)) := by
    funext x; push_cast; ring
  rw [hR, hsp, integral_add hA hBC, integral_add hB hC]
  have e1 : ∫ x : ℝ, ((2 * g' (x - τ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) =
      2 * ∫ x : ℝ, (g' (x - τ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
  have e2 : ∫ x : ℝ, ((2 * g (x - τ') : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) =
      2 * ∫ x : ℝ, (g (x - τ') : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
  have e3 : ∫ x : ℝ, ((2 * ∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) =
      2 * ∫ x : ℝ, ((∫ σ, g σ * g' (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
  rw [e1, e2, e3, Complex.real_smul]; push_cast; ring

lemma Lfun2_zero {g g' : ℝ → ℝ} {τ τ' b b' U : ℝ}
    (hsupp : ∀ σ, σ ∉ Ioc τ b → g σ = 0) (hsupp' : ∀ σ, σ ∉ Ioc τ' b' → g' σ = 0)
    (hU1 : τ + b' ≤ U) (hU2 : τ' + b ≤ U) (hU3 : b + b' ≤ U)
    {θ : ℝ} (h : 2 * θ ≤ τ + τ' ∨ U < 2 * θ) : Lfun2 g g' τ τ' θ = 0 := by
  have h1 : g' (2 * θ - τ) = 0 := hsupp' _ fun hm => by
    rcases h with h | h
    · linarith [hm.1]
    · linarith [hm.2]
  have h2 : g (2 * θ - τ') = 0 := hsupp _ fun hm => by
    rcases h with h | h
    · linarith [hm.1]
    · linarith [hm.2]
  have h3 : ∀ σ, g σ * g' (2 * θ - σ) = 0 := fun σ => by
    by_cases hσ : σ ∈ Ioc τ b
    · rw [hsupp' (2 * θ - σ) fun hm => by
        rcases h with h | h
        · linarith [hm.1, hσ.1]
        · linarith [hm.2, hσ.2]]
      ring
    · rw [hsupp σ hσ]; ring
  simp only [Lfun2, h1, h2, h3, integral_zero]; ring

lemma abs_Lfun2_le {g g' : ℝ → ℝ} {τ b Θ : ℝ} (hτb : τ ≤ b) (hsupp : ∀ σ, σ ∉ Ioc τ b → g σ = 0)
    (hb : ∀ σ, |g σ| ≤ Θ) (hb' : ∀ σ, |g' σ| ≤ Θ) (τ' θ : ℝ) :
    |Lfun2 g g' τ τ' θ| ≤ 4 * Θ + 2 * (Θ ^ 2 * (b - τ)) := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hb 0)
  have hint : ‖∫ σ, g σ * g' (2 * θ - σ)‖ ≤ ∫ σ, (Ioc τ b).indicator (fun _ => Θ ^ 2) σ := by
    refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun σ => ?_)
    · exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
    · by_cases hσ : σ ∈ Ioc τ b
      · rw [indicator_of_mem hσ, Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hb _) (hb' _) (abs_nonneg _) hΘ
      · rw [indicator_of_notMem hσ, hsupp σ hσ]; simp
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    max_eq_left (by linarith), smul_eq_mul, Real.norm_eq_abs] at hint
  unfold Lfun2
  have t1 : |2 * g' (2 * θ - τ)| ≤ 2 * Θ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [hb' (2 * θ - τ)]
  have t2 : |2 * g (2 * θ - τ')| ≤ 2 * Θ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [hb (2 * θ - τ')]
  have t3 : |2 * ∫ σ, g σ * g' (2 * θ - σ)| ≤ 2 * (Θ ^ 2 * (b - τ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have := abs_add_three (2 * g' (2 * θ - τ)) (2 * g (2 * θ - τ')) (2 * ∫ σ, g σ * g' (2 * θ - σ))
  linarith

section concrete

variable {V V' : ℝ → ℝ} {T A : ℝ}

/-- `L₂(τ,τ̃;ϑ)` for two potentials, with transformation operators on the common `[0,T]`. -/
noncomputable def Lprod (V V' : ℝ → ℝ) (T τ τ' θ : ℝ) : ℝ :=
  Lfun2 (gK V T τ) (gK V' T τ') τ τ' θ

/-- **Product representation**: `ψ(τ,k) ψ̃(τ̃,k) = e^{2ikr} + ∫_r^{2T} L₂ e^{2ikϑ} dϑ`,
`r = (τ+τ̃)/2` (here `ψ = e^{ikτ} m̃`). -/
theorem cor_prod (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A)
    (hV' : Measurable V') (hA' : ∀ t, |V' t| ≤ A) (k : ℝ) {τ τ' : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (hτ0' : 0 ≤ τ') (hτ' : τ' ≤ T) :
    (Complex.exp (Complex.I * k * τ) * mt V T k τ) *
      (Complex.exp (Complex.I * k * τ') * mt V' T k τ') =
      Complex.exp (2 * Complex.I * k * ((τ + τ') / 2 : ℝ)) +
      ∫ θ in Ioc ((τ + τ') / 2) (2 * T), (Lprod V V' T τ τ' θ : ℂ) *
        Complex.exp (2 * Complex.I * k * θ) := by
  have hI : ∫ σ in Ioc τ (2 * T - τ), (Kker V T τ σ : ℂ) * Complex.exp (Complex.I * k * σ) =
      ∫ σ, (gK V T τ σ : ℂ) * Complex.exp (Complex.I * k * σ) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext σ
    by_cases h : σ ∈ Ioc τ (2 * T - τ) <;> simp [gK, h]
  have hI' : ∫ σ in Ioc τ' (2 * T - τ'), (Kker V' T τ' σ : ℂ) * Complex.exp (Complex.I * k * σ) =
      ∫ σ, (gK V' T τ' σ : ℂ) * Complex.exp (Complex.I * k * σ) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext σ
    by_cases h : σ ∈ Ioc τ' (2 * T - τ') <;> simp [gK, h]
  have hs := prod_rep (g := gK V T τ) (g' := gK V' T τ')
    ((measurable_Kker hA0 hV hA τ).indicator measurableSet_Ioc) (integrable_gK hA0 hV hA hτ0 hτ)
    ((measurable_Kker hA0 hV' hA' τ').indicator measurableSet_Ioc)
    (integrable_gK hA0 hV' hA' hτ0' hτ') k τ τ'
  rw [psi_K (V := V) k hτ, psi_K (V := V') k hτ', hI, hI', hs]
  refine congrArg (Complex.exp (2 * Complex.I * k * ((τ + τ') / 2 : ℝ)) + ·) ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro θ hθ
    have hsupp : ∀ σ, σ ∉ Ioc τ (2 * T - τ) → gK V T τ σ = 0 := fun σ h => by
      simp [gK, indicator_of_notMem h]
    have hsupp' : ∀ σ, σ ∉ Ioc τ' (2 * T - τ') → gK V' T τ' σ = 0 := fun σ h => by
      simp [gK, indicator_of_notMem h]
    have h0 : Lprod V V' T τ τ' θ = 0 :=
      Lfun2_zero (U := 4 * T) hsupp hsupp' (by linarith) (by linarith) (by linarith) (by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hθ
        rcases hθ with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
    rw [h0]; simp

theorem abs_Lprod_le (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A)
    (hV' : Measurable V') (hA' : ∀ t, |V' t| ≤ A) {τ τ' : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (hτ0' : 0 ≤ τ') (hτ' : τ' ≤ T) (θ : ℝ) :
    |Lprod V V' T τ τ' θ| ≤ 4 * (A * T * Real.exp (A * T ^ 2) / 2) +
      4 * T * (A * T * Real.exp (A * T ^ 2) / 2) ^ 2 := by
  have hsupp : ∀ σ, σ ∉ Ioc τ (2 * T - τ) → gK V T τ σ = 0 := fun σ h => by
    simp [gK, indicator_of_notMem h]
  refine (abs_Lfun2_le (by linarith) hsupp (abs_gK_le hA0 hV hA hτ0 hτ)
    (abs_gK_le hA0 hV' hA' hτ0' hτ') τ' θ).trans ?_
  have : 0 ≤ (A * T * Real.exp (A * T ^ 2) / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Joint measurability of `L₂` in `(τ, τ̃, ϑ)`. -/
lemma measurable_Lprod (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A)
    (hV' : Measurable V') (hA' : ∀ t, |V' t| ≤ A) :
    Measurable fun q : (ℝ × ℝ) × ℝ => Lprod V V' T q.1.1 q.1.2 q.2 := by
  have hG := measurable_gK2 (V := V) (T := T) hA0 hV hA
  have hG' := measurable_gK2 (V := V') (T := T) hA0 hV' hA'
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => gK V' T q.1.2 (2 * q.2 - q.1.1) :=
    hG'.comp ((measurable_snd.comp measurable_fst).prodMk
      (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => 2 * q.2 - q.1.1))
  have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => gK V T q.1.1 (2 * q.2 - q.1.2) :=
    hG.comp ((measurable_fst.comp measurable_fst).prodMk
      (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => 2 * q.2 - q.1.2))
  have h3i : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ =>
      gK V T w.1.1.1 w.2 * gK V' T w.1.1.2 (2 * w.1.2 - w.2) :=
    (hG.comp ((by fun_prop : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ => w.1.1.1).prodMk
      measurable_snd)).mul
      (hG'.comp ((by fun_prop : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ => w.1.1.2).prodMk
        (by fun_prop : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ => 2 * w.1.2 - w.2)))
  have h3 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ∫ σ, gK V T q.1.1 σ * gK V' T q.1.2 (2 * q.2 - σ) :=
    (h3i.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact ((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul 2)

/-- Joint measurability of `L₂(a(s), b(s); ϑ)` in `(s, ϑ)` for measurable `a`, `b`. -/
lemma measurable_Lprod_comp (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A)
    (hV' : Measurable V') (hA' : ∀ t, |V' t| ≤ A) {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun p : ℝ × ℝ => Lprod V V' T (a p.1) (b p.1) p.2 := by
  have hG := measurable_gK2 (V := V) (T := T) hA0 hV hA
  have hG' := measurable_gK2 (V := V') (T := T) hA0 hV' hA'
  have ha1 : Measurable fun p : ℝ × ℝ => a p.1 := ha.comp measurable_fst
  have hb1 : Measurable fun p : ℝ × ℝ => b p.1 := hb.comp measurable_fst
  have h1 : Measurable fun p : ℝ × ℝ => gK V' T (b p.1) (2 * p.2 - a p.1) :=
    hG'.comp (hb1.prodMk ((measurable_snd.const_mul 2).sub ha1))
  have h2 : Measurable fun p : ℝ × ℝ => gK V T (a p.1) (2 * p.2 - b p.1) :=
    hG.comp (ha1.prodMk ((measurable_snd.const_mul 2).sub hb1))
  have ha2 : Measurable fun w : (ℝ × ℝ) × ℝ => a w.1.1 := ha.comp (measurable_fst.comp measurable_fst)
  have hb2 : Measurable fun w : (ℝ × ℝ) × ℝ => b w.1.1 := hb.comp (measurable_fst.comp measurable_fst)
  have h3i : Measurable fun w : (ℝ × ℝ) × ℝ =>
      gK V T (a w.1.1) w.2 * gK V' T (b w.1.1) (2 * w.1.2 - w.2) :=
    (hG.comp (ha2.prodMk measurable_snd)).mul
      (hG'.comp (hb2.prodMk
        (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => 2 * w.1.2 - w.2)))
  have h3 : Measurable fun p : ℝ × ℝ =>
      ∫ σ, gK V T (a p.1) σ * gK V' T (b p.1) (2 * p.2 - σ) :=
    (h3i.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact ((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul 2)

end concrete

end PaperVerify.IM2

#print axioms PaperVerify.IM2.cor_prod
#print axioms PaperVerify.IM2.abs_Lprod_le
#print axioms PaperVerify.IM2.measurable_Lprod
