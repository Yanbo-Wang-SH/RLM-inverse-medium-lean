import PaperVerify.IM2ConvexW
import PaperVerify.IM2RemLowerGI

/-! # integer `s = p + 4` (weak top derivative) — smooth functions in the class

The zero tower and zero medium, the tower of a smooth function, and the derivative bounds for the
two families of examples with a general order `n`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma osc_bounds_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ (n : WithTop ℕ∞) b) {B a K : ℝ}
    (hB : ∀ i ≤ n, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B) (ha : 0 ≤ a) (hK : 1 ≤ K)
    {j : ℕ} (hj : j ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (osc b a K) x| ≤ 8 ^ (n) * B * (a * K ^ j) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by omega) x hx)
  refine (osc_iter_n hb hB ha hK hj hx).trans ?_
  have e : a * (2 ^ j * B * (4 * K) ^ j) = 8 ^ j * B * (a * K ^ j) := by
    rw [mul_pow, show (8:ℝ) = 2 * 4 by norm_num, mul_pow]; ring
  rw [e]
  have h8 : (8:ℝ) ^ j ≤ 8 ^ (n) := pow_le_pow_right₀ (by norm_num) hj
  have : 0 ≤ B * (a * K ^ j) := by positivity
  nlinarith

lemma hfun_bounds_n {n : ℕ} (hn : 1 ≤ n) {b : ℝ → ℝ} (hb : ContDiff ℝ (n : WithTop ℕ∞) b) {B a L : ℝ}
    (hB : ∀ i ≤ n, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B) (ha : 0 ≤ a) (hL : 2 ≤ L)
    {j : ℕ} (hj : j ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (hfun b a L) x| ≤ 8 ^ (n) * B * (a * L ^ j) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by omega) x hx)
  have hL1 : 1 ≤ L := by linarith
  refine (hfun_iter_n hb hB ha hL hj hx).trans ?_
  have hLj : (1:ℝ) ≤ L ^ j := one_le_pow₀ hL1
  have h4 : (4:ℝ) ^ j ≤ 4 ^ (n) := pow_le_pow_right₀ (by norm_num) hj
  have h48 : 2 * (4:ℝ) ^ (n) ≤ 8 ^ (n) := by
    rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow]
    have : (2:ℝ) ≤ 2 ^ (n) := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n) := pow_le_pow_right₀ (by norm_num) hn
    have h4p : (0:ℝ) < 4 ^ (n) := by positivity
    nlinarith
  have e : 2 ^ j * (2 * L) ^ j = (4:ℝ) ^ j * L ^ j := by
    rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have h1 : 1 + 2 ^ j * (2 * L) ^ j ≤ 8 ^ (n) * L ^ j := by
    rw [e]
    have h4j : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have : (4:ℝ) ^ j * L ^ j ≤ 4 ^ (n) * L ^ j :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h5 : (1:ℝ) ≤ 4 ^ (n) * L ^ j := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h48 (by positivity : (0:ℝ) ≤ L ^ j)]
  calc a * B * (1 + 2 ^ j * (2 * L) ^ j) ≤ a * B * (8 ^ (n) * L ^ j) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 ^ (n) * B * (a * L ^ j) := by ring

section W

variable {p : ℕ}

/-- the zero tower -/
noncomputable def tow0W (p : ℕ) : TowW p where
  D := fun _ _ => 0
  dD := fun _ _ x _ => hasDerivAt_const x 0
  wTop := fun x _ y _ _ => by simp
  cD := fun _ _ => continuousOn_const
  iTop := intervalIntegrable_const
  iTop2 := intervalIntegrable_const

lemma tow0W_nsq (p : ℕ) : (tow0W p).nsq = 0 := by
  unfold TowW.nsq
  show (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, (0:ℝ) ^ 2) = 0
  simp

lemma sub_tow0W (T : TowW p) : (TowW.sub (tow0W p) T).nsq = T.nsq := by
  have h : ∀ j, (TowW.sub (tow0W p) T).D j = T.D j := fun j => by
    funext x; show T.D j x - 0 = T.D j x; ring
  unfold TowW.nsq
  simp only [h]

/-- the zero medium -/
noncomputable def med0W (p : ℕ) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : MedW p where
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
  T := tow0W p
  e0 := rfl
  e1 := rfl
  e2 := rfl
  e3 := rfl

lemma med0W_mem (p : ℕ) {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    (med0W p hμ hμ1).InZW μ (tow0W p) R := by
  refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
  show (TowW.sub (tow0W p) (tow0W p)).nsq ≤ R ^ 2
  rw [sub_tow0W, tow0W_nsq]; positivity

/-- the tower of a smooth function -/
noncomputable def towOfW (f : ℝ → ℝ) (hf : ContDiff ℝ ((p + 4 : ℕ) : WithTop ℕ∞) f) : TowW p where
  D := fun j => iteratedDeriv j f
  dD := fun j hj x _ => hasDerivAt_iter_n (n := p + 4) hf j (by omega) x
  wTop := WDer.of_hasDerivAt (cont_iter_n (n := p + 4) hf (p + 3) (by omega)).continuousOn
    (fun x _ => hasDerivAt_iter_n (n := p + 4) hf (p + 3) (by omega) x)
    ((cont_iter_n (n := p + 4) hf (p + 4) le_rfl).intervalIntegrable _ _)
  cD := fun j hj => (cont_iter_n (n := p + 4) hf j (by omega)).continuousOn
  iTop := (cont_iter_n (n := p + 4) hf (p + 4) le_rfl).intervalIntegrable _ _
  iTop2 := (psq (cont_iter_n (n := p + 4) hf (p + 4) le_rfl).continuousOn).intervalIntegrable_of_Icc zero_le_one

lemma towOfW_nsq_le {f : ℝ → ℝ} (hf : ContDiff ℝ ((p + 4 : ℕ) : WithTop ℕ∞) f) {E : ℝ}
    (hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j f x| ≤ E) :
    (towOfW f hf).nsq ≤ ((p:ℝ) + 5) * E ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.range (p + 5))
    (f := fun j => ∫ x in (0:ℝ)..1, iteratedDeriv j f x ^ 2) (g := fun _ => E ^ 2)
    (fun j hj => int_sq_le_const (cont_iter_n (n := p + 4) hf j (by have := Finset.mem_range.1 hj; omega))
      (hE j (by have := Finset.mem_range.1 hj; omega)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  push_cast at h
  exact h

/-- a smooth function vanishing outside `(0,1)` as a medium of the class -/
noncomputable def smoothW (f : ℝ → ℝ) (hf : ContDiff ℝ ((p + 4 : ℕ) : WithTop ℕ∞) f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) {μ : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + f x) :
    MedW p where
  q := f
  q1 := iteratedDeriv 1 f
  q2 := iteratedDeriv 2 f
  q3 := iteratedDeriv 3 f
  μ0 := μ
  hμ0 := hμ
  hd := fun x => by
    have := hasDerivAt_iter_n (n := p + 4) hf 0 (by omega) x
    rwa [iteratedDeriv_zero] at this
  hc1 := cont_iter_n (n := p + 4) hf 1 (by omega)
  h0 := h0
  hμ := lb
  hd2 := fun x _ => hasDerivAt_iter_n (n := p + 4) hf 1 (by omega) x
  hd3 := fun x _ => hasDerivAt_iter_n (n := p + 4) hf 2 (by omega) x
  hc2 := (cont_iter_n (n := p + 4) hf 2 (by omega)).continuousOn
  hc3 := (cont_iter_n (n := p + 4) hf 3 (by omega)).continuousOn
  hm2 := (cont_iter_n (n := p + 4) hf 2 (by omega)).measurable
  T := towOfW f hf
  e0 := iteratedDeriv_zero
  e1 := rfl
  e2 := rfl
  e3 := rfl

end W

theorem smoothW_mem {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((p + 4 : ℕ) : WithTop ℕ∞) f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) (lb : ∀ x, μ ≤ 1 + f x) {E : ℝ}
    (hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j f x| ≤ E)
    (hGE : ((p:ℝ) + 5) * E ^ 2 ≤ R ^ 2) :
    ∃ M : MedW p, M.InZW μ (tow0W p) R ∧ M.toMed.q = f ∧
      diffNW (med0W p hμ hμ1) M ≤ ((p:ℝ) + 5) * E ^ 2 := by
  have hn := towOfW_nsq_le hf hE
  refine ⟨smoothW f hf h0 hμ lb, ⟨hμ, lb, ?_⟩, rfl, ?_⟩
  · show (TowW.sub (tow0W p) (towOfW f hf)).nsq ≤ R ^ 2
    rw [sub_tow0W]; exact hn.trans hGE
  · show (TowW.sub (tow0W p) (towOfW f hf)).nsq ≤ _
    rw [sub_tow0W]; exact hn

end PaperVerify.IM2

#print axioms PaperVerify.IM2.smoothW_mem
