import PaperVerify.RLMHs

/-! # Hölder continuity from the Slobodeckij seminorm (`σ > 1/2`)

`|g(x) - g(y)| ≤ 2√2 (1 - 2^{-(σ-1/2)})⁻¹ |x - y|^{σ-1/2} [g]_σ` on `[0,1]`
(dyadic chains of means towards the two endpoints of `[x,y]`, as in `sup_frac`). -/

open MeasureTheory Set
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.InterpFrac (Sem halve ci)

lemma chain_est {σ : ℝ} (hσ : 1/2 < σ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hS : Sem σ g 0 1 ≠ ⊤) {l p : ℝ} (hl : 0 < l) (c : ℕ → ℝ) (h0 : ∀ k, 0 ≤ c k)
    (h1 : ∀ k, c k + l * (1/2:ℝ) ^ k ≤ 1) (hp : ∀ k, c k ≤ p ∧ p ≤ c k + l * (1/2:ℝ) ^ k)
    (hs : ∀ k, c k ≤ c (k + 1) ∧
      c (k + 1) + l * (1/2:ℝ) ^ (k + 1) ≤ c k + 2 * (l * (1/2:ℝ) ^ (k + 1))) :
    |g p - (∫ y in c 0..c 0 + l, g y) / l| ≤
      Real.sqrt 2 / (1 - (1/2:ℝ) ^ (σ - 1/2)) *
        (l ^ (σ - 1/2) * Real.sqrt (Sem σ g 0 1).toReal) := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = (Sem σ g 0 1).toReal := ⟨_, rfl⟩
  rw [← hSd]
  have hS0 : 0 ≤ S := by rw [hSd]; exact ENNReal.toReal_nonneg
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1/2:ℝ) ^ (σ - 1/2) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = l ^ (σ - 1/2) := ⟨_, rfl⟩
  rw [← hd]
  have hd0 : 0 ≤ d := by rw [hd]; exact Real.rpow_nonneg hl.le _
  have hd2 : l ^ (2 * σ - 1) = d ^ 2 := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring
  have hx : p ∈ Icc (0:ℝ) 1 :=
    ⟨(h0 0).trans (hp 0).1, (hp 0).2.trans (h1 0)⟩
  obtain ⟨avg, havg⟩ : ∃ avg : ℕ → ℝ,
      avg = fun k => (∫ y in c k..c k + l * (1/2:ℝ) ^ k, g y) / (l * (1/2:ℝ) ^ k) := ⟨_, rfl⟩
  have hstep : ∀ k : ℕ, |avg (k + 1) - avg k| ≤ Real.sqrt 2 * r ^ k * (d * Real.sqrt S) := by
    intro k
    have hpw : l * (1/2:ℝ) ^ k = 2 * (l * (1/2:ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    have h := halve (by linarith) hg (c := c k) (c' := c (k + 1)) (h := l * (1/2:ℝ) ^ (k + 1))
      (by positivity) (h0 k) (hs k).1 (hs k).2 (by rw [← hpw]; exact h1 k) hS
    rw [← hpw, ← hSd] at h
    rw [havg]
    refine h.trans (le_of_eq ?_)
    have e : (l * (1/2:ℝ) ^ k) ^ (2 * σ - 1) = (d * r ^ k) ^ 2 := by
      rw [Real.mul_rpow hl.le (by positivity), hd2, mul_pow]
      congr 1
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (mul_nonneg hd0 (pow_nonneg hr0 k))]
    ring
  have htel : ∀ n : ℕ, |avg n - avg 0| ≤
      Real.sqrt 2 * (d * Real.sqrt S) * ∑ k ∈ Finset.range n, r ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := hstep n
      have h3 := abs_sub_le (avg (n + 1)) (avg n) (avg 0)
      have e : Real.sqrt 2 * (d * Real.sqrt S) * (∑ k ∈ Finset.range n, r ^ k + r ^ n) =
          Real.sqrt 2 * (d * Real.sqrt S) * ∑ k ∈ Finset.range n, r ^ k +
            Real.sqrt 2 * r ^ n * (d * Real.sqrt S) := by ring
      rw [e]; linarith
  have hgeo : ∀ n : ℕ, ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
    intro n
    rw [geom_sum_eq hr1.ne n]
    have : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      rw [← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq]
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)
  have hbound : ∀ n : ℕ, |avg n - avg 0| ≤ Real.sqrt 2 / (1 - r) * (d * Real.sqrt S) := by
    intro n
    have h1' := htel n
    have h2 := mul_le_mul_of_nonneg_left (hgeo n)
      (mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hd0 (Real.sqrt_nonneg S)))
    have : Real.sqrt 2 * (d * Real.sqrt S) * (1 / (1 - r)) =
        Real.sqrt 2 / (1 - r) * (d * Real.sqrt S) := by ring
    linarith
  have ha0 : avg 0 = (∫ y in c 0..c 0 + l, g y) / l := by
    rw [havg]; simp only [pow_zero, mul_one]
  rw [← ha0]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hg p hx) ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hl) (by norm_num : (1/2:ℝ) < 1)
  have hln : l * (1/2:ℝ) ^ n < δ := by
    have := mul_lt_mul_of_pos_left hn hl
    rwa [mul_div_cancel₀ _ hl.ne'] at this
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = l * (1/2:ℝ) ^ n := ⟨_, rfl⟩
  have hhp : 0 < h := by rw [hh]; positivity
  have c0 := h0 n
  have c3 := h1 n
  have cp := hp n
  rw [← hh] at c3 cp hln
  have hclose : |avg n - g p| ≤ ε := by
    have hgi : IntervalIntegrable g volume (c n) (c n + h) :=
      ci (by linarith) (hg.mono (Icc_subset_Icc c0 c3))
    have e : avg n - g p = (∫ y in c n..c n + h, (g y - g p)) / h := by
      rw [havg]
      show (∫ y in c n..c n + l * (1/2:ℝ) ^ n, g y) / (l * (1/2:ℝ) ^ n) - g p = _
      rw [← hh, intervalIntegral.integral_sub hgi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      field_simp
    rw [e, abs_div, abs_of_pos hhp, div_le_iff₀ hhp]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c n) (b := c n + h)
      (f := fun y => g y - g p) (C := ε) (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        have hyI : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hdd : dist y p < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, cp.1, cp.2]
        have := hcont hyI hdd
        rw [Real.dist_eq] at this
        exact this.le)
    rw [add_sub_cancel_left, abs_of_pos hhp, Real.norm_eq_abs] at this
    linarith
  have h3 := hbound n
  have h4 := abs_sub_le (g p) (avg n) (avg 0)
  rw [abs_sub_comm (g p) (avg n)] at h4
  linarith

/-- **Hölder continuity** `H^σ(0,1) ↪ C^{0,σ-1/2}`. -/
theorem holder_frac {σ : ℝ} (hσ : 1/2 < σ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hS : Sem σ g 0 1 ≠ ⊤) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x < y) :
    |g x - g y| ≤ 2 * (Real.sqrt 2 / (1 - (1/2:ℝ) ^ (σ - 1/2)) *
      ((y - x) ^ (σ - 1/2) * Real.sqrt (Sem σ g 0 1).toReal)) := by
  have hl : 0 < y - x := sub_pos.2 hxy
  have hpow : ∀ k : ℕ, (1/2:ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : ∀ k : ℕ, 0 < (1/2:ℝ) ^ k := fun k => by positivity
  have a1 := chain_est hσ hg hS hl (p := x) (fun _ => x) (fun _ => hx.1)
    (fun k => by nlinarith [hpow k, hy.2]) (fun k => ⟨le_rfl, by nlinarith [hpos k]⟩)
    (fun k => ⟨le_rfl, by nlinarith [hpos (k + 1)]⟩)
  have a2 := chain_est hσ hg hS hl (p := y) (fun k => y - (y - x) * (1/2:ℝ) ^ k)
    (fun k => by nlinarith [hpow k, hx.1]) (fun k => by linarith [hy.2])
    (fun k => ⟨by nlinarith [hpos k], by linarith⟩)
    (fun k => ⟨by rw [pow_succ]; nlinarith [hpos k], by rw [pow_succ]; nlinarith [hpos k]⟩)
  simp only [pow_zero, mul_one, sub_sub_cancel, add_sub_cancel] at a1 a2
  have h := abs_sub_le (g x) ((∫ t in x..y, g t) / (y - x)) (g y)
  rw [abs_sub_comm ((∫ t in x..y, g t) / (y - x)) (g y)] at h
  linarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.holder_frac
