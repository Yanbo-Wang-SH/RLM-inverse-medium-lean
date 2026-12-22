import PaperVerify.IM2LowerGen
import PaperVerify.IM2ConvexI

/-! # `s > 4` — smooth functions as media of the classes `s = p + 4 + σ` and
`s = p + 5`, with bounds for their norms; the zero medium and the zero reference. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma semn_le {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {σ S3 S4 ρ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hρ : 0 < ρ) (h3 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv n f x| ≤ S3)
    (h4 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv (n + 1) f x| ≤ S4) :
    Sem σ (iteratedDeriv n f) 0 1 ≠ ⊤ ∧ (Sem σ (iteratedDeriv n f) 0 1).toReal ≤
      2 * (S4 ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ)) +
        (2 * S3) ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ))) := by
  refine Sem_lip_fin hσ0 hσ1 hρ (fun x hx y hy => ?_) (fun x hx y hy => ?_)
  · have a := h3 x (Ioc_subset_Icc_self hx)
    have b := h3 y (Ioc_subset_Icc_self hy)
    have := abs_sub (iteratedDeriv n f x) (iteratedDeriv n f y)
    linarith
  · have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv n f)
      (C := S4) (fun z _ => (hf.differentiable_iteratedDeriv n
        (mod_cast (Nat.lt_succ_self n))) z)
      (fun z hz => by rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact h4 z hz)
      (Ioc_subset_Icc_self hy) (Ioc_subset_Icc_self hx)
    simpa [Real.norm_eq_abs] using this

section G

variable {p : ℕ} {σ : ℝ}

/-- the zero tower -/
noncomputable def tow0G (p : ℕ) (σ : ℝ) : TowG p σ where
  D := fun _ _ => 0
  dD := fun _ _ x _ => hasDerivAt_const x 0
  cD := fun _ _ => continuousOn_const
  cTop := continuous_const
  fin := sem_zero σ

lemma tow0G_nsq (p : ℕ) (σ : ℝ) : (tow0G p σ).nsq = 0 := by
  have h : Sem σ (fun _ => (0:ℝ)) 0 1 = 0 := by simp [Sem]
  unfold TowG.nsq
  show (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, (0:ℝ) ^ 2) +
    (Sem σ (fun _ => (0:ℝ)) 0 1).toReal = 0
  rw [h]; simp

lemma sub_tow0G (T : TowG p σ) : (TowG.sub (tow0G p σ) T).nsq = T.nsq := by
  have h : ∀ j, (TowG.sub (tow0G p σ) T).D j = T.D j := fun j => by
    funext x; show T.D j x - 0 = T.D j x; ring
  unfold TowG.nsq
  simp only [h]

/-- the zero medium -/
noncomputable def med0G (p : ℕ) (σ : ℝ) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : MedG p σ where
  q := fun _ => 0
  q1 := fun _ => 0
  q2 := fun _ => 0
  q3 := fun _ => 0
  μ0 := μ
  hμ0 := hμ
  hd := fun x => hasDerivAt_const x 0
  hc1 := continuous_const
  h0 := fun _ _ => rfl
  hμ := fun x => by show μ ≤ 1 + 0; linarith
  hd2 := fun x _ => hasDerivAt_const x 0
  hd3 := fun x _ => hasDerivAt_const x 0
  hc2 := continuousOn_const
  hc3 := continuousOn_const
  hm2 := measurable_const
  T := tow0G p σ
  e0 := rfl
  e1 := rfl
  e2 := rfl
  e3 := rfl

lemma med0G_mem (p : ℕ) (σ : ℝ) {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    (med0G p σ hμ hμ1).InZG μ (tow0G p σ) R := by
  refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
  show (TowG.sub (tow0G p σ) (tow0G p σ)).nsq ≤ R ^ 2
  rw [sub_tow0G, tow0G_nsq]; positivity

/-- the tower of a smooth function -/
noncomputable def towOfG (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : ℝ → ℝ) (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f) :
    TowG p σ where
  D := fun j => iteratedDeriv j f
  dD := fun j hj x _ => hasDerivAt_iter_n (n := p + 5) hf j (by omega) x
  cD := fun j hj => (cont_iter_n (n := p + 5) hf j (by omega)).continuousOn
  cTop := cont_iter_n (n := p + 5) hf (p + 4) (by omega)
  fin := by
    obtain ⟨B, -, hB⟩ := exists_B_n (n := p + 5) hf
    exact (semn_le (n := p + 4) hf hσ0 hσ1 one_pos (hB (p + 4) (by omega))
      (hB (p + 5) le_rfl)).1

lemma towOfG_nsq_le (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : ℝ → ℝ} (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f)
    {E E' ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j f x| ≤ E)
    (hE' : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv (p + 5) f x| ≤ E') :
    (towOfG hσ0 hσ1 f hf).nsq ≤ ((p:ℝ) + 5) * E ^ 2 +
      2 * (E' ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ)) + (2 * E) ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ))) := by
  have hs : ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, iteratedDeriv j f x ^ 2 ≤
      ((p:ℝ) + 5) * E ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.range (p + 5))
      (f := fun j => ∫ x in (0:ℝ)..1, iteratedDeriv j f x ^ 2) (g := fun _ => E ^ 2)
      (fun j hj => int_sq_le_const (cont_iter_n (n := p + 5) hf j (by have := Finset.mem_range.1 hj; omega))
        (hE j (by have := Finset.mem_range.1 hj; omega)))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hS := (semn_le (n := p + 4) hf hσ0 hσ1 hρ (hE (p + 4) le_rfl) hE').2
  unfold TowG.nsq
  show (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, iteratedDeriv j f x ^ 2) +
    (Sem σ (iteratedDeriv (p + 4) f) 0 1).toReal ≤ _
  linarith

/-- a smooth function vanishing outside `(0,1)` as a medium of the class -/
noncomputable def smoothG (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : ℝ → ℝ) (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) {μ : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + f x) :
    MedG p σ where
  q := f
  q1 := iteratedDeriv 1 f
  q2 := iteratedDeriv 2 f
  q3 := iteratedDeriv 3 f
  μ0 := μ
  hμ0 := hμ
  hd := fun x => by
    have := hasDerivAt_iter_n (n := p + 5) hf 0 (by omega) x
    rwa [iteratedDeriv_zero] at this
  hc1 := cont_iter_n (n := p + 5) hf 1 (by omega)
  h0 := h0
  hμ := lb
  hd2 := fun x _ => hasDerivAt_iter_n (n := p + 5) hf 1 (by omega) x
  hd3 := fun x _ => hasDerivAt_iter_n (n := p + 5) hf 2 (by omega) x
  hc2 := (cont_iter_n (n := p + 5) hf 2 (by omega)).continuousOn
  hc3 := (cont_iter_n (n := p + 5) hf 3 (by omega)).continuousOn
  hm2 := (cont_iter_n (n := p + 5) hf 2 (by omega)).measurable
  T := towOfG hσ0 hσ1 f hf
  e0 := iteratedDeriv_zero
  e1 := rfl
  e2 := rfl
  e3 := rfl

end G

section I

variable {p : ℕ}

/-- the zero tower -/
noncomputable def tow0I (p : ℕ) : TowI p where
  D := fun _ _ => 0
  dD := fun _ _ x _ => hasDerivAt_const x 0
  cD := fun _ _ => continuousOn_const
  iTop := intervalIntegrable_const
  iTop2 := intervalIntegrable_const

lemma tow0I_nsq (p : ℕ) : (tow0I p).nsq = 0 := by
  unfold TowI.nsq
  show (∑ j ∈ Finset.range (p + 6), ∫ x in (0:ℝ)..1, (0:ℝ) ^ 2) = 0
  simp

lemma sub_tow0I (T : TowI p) : (TowI.sub (tow0I p) T).nsq = T.nsq := by
  have h : ∀ j, (TowI.sub (tow0I p) T).D j = T.D j := fun j => by
    funext x; show T.D j x - 0 = T.D j x; ring
  unfold TowI.nsq
  simp only [h]

/-- the zero medium -/
noncomputable def med0I (p : ℕ) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : MedI p where
  q := fun _ => 0
  q1 := fun _ => 0
  q2 := fun _ => 0
  q3 := fun _ => 0
  μ0 := μ
  hμ0 := hμ
  hd := fun x => hasDerivAt_const x 0
  hc1 := continuous_const
  h0 := fun _ _ => rfl
  hμ := fun x => by show μ ≤ 1 + 0; linarith
  hd2 := fun x _ => hasDerivAt_const x 0
  hd3 := fun x _ => hasDerivAt_const x 0
  hc2 := continuousOn_const
  hc3 := continuousOn_const
  hm2 := measurable_const
  T := tow0I p
  e0 := rfl
  e1 := rfl
  e2 := rfl
  e3 := rfl

lemma med0I_mem (p : ℕ) {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    (med0I p hμ hμ1).InZI μ (tow0I p) R := by
  refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
  show (TowI.sub (tow0I p) (tow0I p)).nsq ≤ R ^ 2
  rw [sub_tow0I, tow0I_nsq]; positivity

/-- the tower of a smooth function -/
noncomputable def towOfI (f : ℝ → ℝ) (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f) : TowI p where
  D := fun j => iteratedDeriv j f
  dD := fun j hj x _ => hasDerivAt_iter_n (n := p + 5) hf j (by omega) x
  cD := fun j hj => (cont_iter_n (n := p + 5) hf j (by omega)).continuousOn
  iTop := (cont_iter_n (n := p + 5) hf (p + 5) le_rfl).intervalIntegrable _ _
  iTop2 := (psq (cont_iter_n (n := p + 5) hf (p + 5) le_rfl).continuousOn).intervalIntegrable_of_Icc zero_le_one

lemma towOfI_nsq_le {f : ℝ → ℝ} (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f) {E : ℝ}
    (hE : ∀ j, j ≤ p + 5 → ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j f x| ≤ E) :
    (towOfI f hf).nsq ≤ ((p:ℝ) + 6) * E ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.range (p + 6))
    (f := fun j => ∫ x in (0:ℝ)..1, iteratedDeriv j f x ^ 2) (g := fun _ => E ^ 2)
    (fun j hj => int_sq_le_const (cont_iter_n (n := p + 5) hf j (by have := Finset.mem_range.1 hj; omega))
      (hE j (by have := Finset.mem_range.1 hj; omega)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  push_cast at h
  exact h

/-- a smooth function vanishing outside `(0,1)` as a medium of the class -/
noncomputable def smoothI (f : ℝ → ℝ) (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) {μ : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + f x) :
    MedI p where
  q := f
  q1 := iteratedDeriv 1 f
  q2 := iteratedDeriv 2 f
  q3 := iteratedDeriv 3 f
  μ0 := μ
  hμ0 := hμ
  hd := fun x => by
    have := hasDerivAt_iter_n (n := p + 5) hf 0 (by omega) x
    rwa [iteratedDeriv_zero] at this
  hc1 := cont_iter_n (n := p + 5) hf 1 (by omega)
  h0 := h0
  hμ := lb
  hd2 := fun x _ => hasDerivAt_iter_n (n := p + 5) hf 1 (by omega) x
  hd3 := fun x _ => hasDerivAt_iter_n (n := p + 5) hf 2 (by omega) x
  hc2 := (cont_iter_n (n := p + 5) hf 2 (by omega)).continuousOn
  hc3 := (cont_iter_n (n := p + 5) hf 3 (by omega)).continuousOn
  hm2 := (cont_iter_n (n := p + 5) hf 2 (by omega)).measurable
  T := towOfI f hf
  e0 := iteratedDeriv_zero
  e1 := rfl
  e2 := rfl
  e3 := rfl

end I

end PaperVerify.IM2
