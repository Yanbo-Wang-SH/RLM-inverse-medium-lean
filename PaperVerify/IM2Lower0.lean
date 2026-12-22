import PaperVerify.IM2H4

/-! # sharpness examples, preparations

* the zero medium: `φ₊ = e^{ikx}`, `𝓔 = e^{2ikx}`, `DF(0)h = -ik ∫ h e^{2ikx}`;
* `smoothMed`: a `C⁴` function vanishing outside `(0,1)` as a medium of the `H⁴` class;
* `iter_prod_le`: `|(b cos(λ·))^{(j)}| ≤ 2^j B λ^j` for `j ≤ 4`, `λ ≥ 1`. -/

open MeasureTheory Set Filter

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma jost_q0 (k x : ℝ) : jost (fun _ => 0) k x = Complex.exp (Complex.I * k * x) := by
  have h := jost_eq (q := fun _ => (0:ℝ)) (k := k) continuous_const (fun _ _ => rfl) x
  rw [h]
  simp [jK]

lemma Ef_q0 (k x : ℝ) : Ef (fun _ => 0) k x = Complex.exp (2 * Complex.I * k * x) := by
  rw [Ef, jost_q0, jost_q0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_one,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

lemma DF_q0 (h : ℝ → ℝ) (k : ℝ) : DF (fun _ => 0) h k =
    -(Complex.I * k) * ∫ t in (0:ℝ)..1, (h t : ℂ) * Complex.exp (2 * Complex.I * k * t) := by
  simp only [DF, Ef_q0]

/-- the reference `q_ref = 0` -/
noncomputable def ref0 : Ref4 where
  r0 := fun _ => 0
  r1 := fun _ => 0
  r2 := fun _ => 0
  r3 := fun _ => 0
  r4 := fun _ => 0
  d0 := fun x _ => hasDerivAt_const x 0
  d1 := fun x _ => hasDerivAt_const x 0
  d2 := fun x _ => hasDerivAt_const x 0
  d3 := fun x _ => hasDerivAt_const x 0
  c0 := continuousOn_const
  c1 := continuousOn_const
  c2 := continuousOn_const
  c3 := continuousOn_const
  i4 := intervalIntegrable_const
  i4s := intervalIntegrable_const

/-- the zero medium -/
noncomputable def med0 {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : MedH4 where
  q := fun _ => 0
  q1 := fun _ => 0
  q2 := fun _ => 0
  q3 := fun _ => 0
  q4 := fun _ => 0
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
  hd4 := fun x _ => hasDerivAt_const x 0
  i4 := intervalIntegrable_const
  i4s := intervalIntegrable_const

lemma hasDerivAt_iter {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (j : ℕ) (hj : j < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv j (mod_cast hj)) x).hasDerivAt

lemma cont_iter {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (j : ℕ) (hj : j ≤ 4) :
    Continuous (iteratedDeriv j f) := hf.continuous_iteratedDeriv j (mod_cast hj)

/-- a `C⁴` function vanishing outside `(0,1)` as a medium -/
noncomputable def smoothMed (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) {μ : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + f x) :
    MedH4 where
  q := f
  q1 := iteratedDeriv 1 f
  q2 := iteratedDeriv 2 f
  q3 := iteratedDeriv 3 f
  q4 := iteratedDeriv 4 f
  μ0 := μ
  hμ0 := hμ
  hd := fun x => by
    have := hasDerivAt_iter hf 0 (by norm_num) x
    rwa [iteratedDeriv_zero] at this
  hc1 := cont_iter hf 1 (by norm_num)
  h0 := h0
  hμ := lb
  hd2 := fun x _ => hasDerivAt_iter hf 1 (by norm_num) x
  hd3 := fun x _ => hasDerivAt_iter hf 2 (by norm_num) x
  hc2 := (cont_iter hf 2 (by norm_num)).continuousOn
  hc3 := (cont_iter hf 3 (by norm_num)).continuousOn
  hm2 := (cont_iter hf 2 (by norm_num)).measurable
  hd4 := fun x _ => hasDerivAt_iter hf 3 (by norm_num) x
  i4 := (cont_iter hf 4 le_rfl).intervalIntegrable _ _
  i4s := ((cont_iter hf 4 le_rfl).pow 2).intervalIntegrable _ _

lemma exists_B {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B := by
  have hc : Continuous fun x => ∑ i ∈ Finset.range 5, |iteratedDeriv i b x| :=
    continuous_finsetSum _ fun i hi =>
      (cont_iter hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun i hi x hx => ?_⟩
  have h1 := hC x hx
  have h2 : |iteratedDeriv i b x| ≤ ∑ i ∈ Finset.range 5, |iteratedDeriv i b x| :=
    Finset.single_le_sum (f := fun i => |iteratedDeriv i b x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))
  exact (h2.trans ((le_abs_self _).trans h1)).trans (le_max_left _ _)

lemma iter_prod_le {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) {B lam : ℝ} (hl : 1 ≤ lam) {x : ℝ}
    (hB : ∀ i ≤ 4, |iteratedDeriv i b x| ≤ B) {j : ℕ} (hj : j ≤ 4) :
    |iteratedDeriv j (fun y => b y * Real.cos (lam * y)) x| ≤ 2 ^ j * B * lam ^ j := by
  have hl0 : 0 ≤ lam := by linarith
  have hc : ContDiff ℝ 4 (fun y : ℝ => Real.cos (lam * y)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have h := norm_iteratedFDeriv_mul_le hb hc x (n := j) (mod_cast hj)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num))
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i b x‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun y => Real.cos (lam * y)) x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B * lam ^ j) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := hB i (hi'.trans hj)
        have h2 : |iteratedDeriv (j - i) (fun y => Real.cos (lam * y)) x| ≤ lam ^ j := by
          rw [iteratedDeriv_comp_const_mul Real.contDiff_cos lam]
          show |lam ^ (j - i) * iteratedDeriv (j - i) Real.cos (lam * x)| ≤ lam ^ j
          rw [abs_mul, abs_of_nonneg (pow_nonneg hl0 _)]
          calc lam ^ (j - i) * |iteratedDeriv (j - i) Real.cos (lam * x)|
              ≤ lam ^ (j - i) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one _ _)
                  (pow_nonneg hl0 _)
            _ ≤ lam ^ j := by rw [mul_one]; exact pow_le_pow_right₀ hl (Nat.sub_le _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) hB0
    _ = 2 ^ j * B * lam ^ j := by
        rw [← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [this]; ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.DF_q0
#print axioms PaperVerify.IM2.iter_prod_le
