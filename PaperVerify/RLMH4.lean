import PaperVerify.RLMCorRem
import PaperVerify.RLMUniform
import PaperVerify.Interp4

/-! # The paper with the `H⁴` class (`s = 4`)

The class `Z` of the paper with `s = 4`:
`q ∈ H⁴(0,1)` (here: `q ∈ C³[0,1]`, `q'''` differentiable on `(0,1)` with `q'''' ∈ L²`),
`q = q' = 0` at the endpoints, `1 + q ≥ μ₀`, `‖q - q_ref‖_{H⁴} ≤ R_Z`.

* `sup_le`: the one-dimensional Sobolev embedding `|g(x)| ≤ ‖g‖_{L²} + ‖g'‖_{L²}`;
* `InZH4.toInZ`: `H⁴ ↪ C³`, so the class is contained in `InZ(μ₀, Q)` with `Q` explicit;
* `thm_ls_H4`, `thm_rem_H4`: thm:ls and thm:rem for the `H⁴` class, constants depending only
  on `(μ₀, q_ref, R_Z)`, and the defect `β‖h‖_{H⁴}` as in (A1);
* `cor_rem_H4`: cor:rem with the paper's exponent `κ = 2 - 1/s = 7/4`, via the
  Gagliardo–Nirenberg inequality `PaperVerify.Interp.interp`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

/-- a medium in the `H⁴` class -/
structure MedH4 extends Med where
  q4 : ℝ → ℝ
  hd4 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q3 (q4 x) x
  i4 : IntervalIntegrable q4 volume 0 1
  i4s : IntervalIntegrable (fun x => q4 x ^ 2) volume 0 1

/-- the reference function `q_ref ∈ H⁴` -/
structure Ref4 where
  r0 : ℝ → ℝ
  r1 : ℝ → ℝ
  r2 : ℝ → ℝ
  r3 : ℝ → ℝ
  r4 : ℝ → ℝ
  d0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r0 (r1 x) x
  d1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r1 (r2 x) x
  d2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r2 (r3 x) x
  d3 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r3 (r4 x) x
  c0 : ContinuousOn r0 (Icc 0 1)
  c1 : ContinuousOn r1 (Icc 0 1)
  c2 : ContinuousOn r2 (Icc 0 1)
  c3 : ContinuousOn r3 (Icc 0 1)
  i4 : IntervalIntegrable r4 volume 0 1
  i4s : IntervalIntegrable (fun x => r4 x ^ 2) volume 0 1

/-- `‖(f₀,…,f₄)‖²_{H⁴} = Σ ∫₀¹ f_j²` -/
noncomputable def H4sq (f0 f1 f2 f3 f4 : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, f0 x ^ 2) + (∫ x in (0:ℝ)..1, f1 x ^ 2) + (∫ x in (0:ℝ)..1, f2 x ^ 2) +
    (∫ x in (0:ℝ)..1, f3 x ^ 2) + ∫ x in (0:ℝ)..1, f4 x ^ 2

namespace Ref4
noncomputable def nsq (r : Ref4) : ℝ := H4sq r.r0 r.r1 r.r2 r.r3 r.r4
end Ref4

namespace MedH4

/-- `‖q - q_ref‖²_{H⁴}` -/
noncomputable def dist2 (M : MedH4) (r : Ref4) : ℝ :=
  H4sq (fun x => M.q x - r.r0 x) (fun x => M.q1 x - r.r1 x) (fun x => M.q2 x - r.r2 x)
    (fun x => M.q3 x - r.r3 x) (fun x => M.q4 x - r.r4 x)

/-- `‖q‖²_{H⁴}` -/
noncomputable def nsq (M : MedH4) : ℝ := H4sq M.q M.q1 M.q2 M.q3 M.q4

/-- the class `Z` with `s = 4` -/
structure InZH4 (M : MedH4) (μ : ℝ) (r : Ref4) (R : ℝ) : Prop where
  hμ : 0 < μ
  lb : ∀ x, μ ≤ 1 + M.q x
  dist : M.dist2 r ≤ R ^ 2

end MedH4

/-! ### the one-dimensional Sobolev embedding -/

lemma L1_le_L2 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1) :
    ∫ x in (0:ℝ)..1, |f x| ≤ Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) := by
  have h := PaperVerify.Interp.cs_interval (f := fun x => |f x|) (g := fun _ => (1:ℝ)) zero_le_one
    (by simpa only [abs_mul_abs_self, sq] using hf2) intervalIntegrable_const (by simpa using hf.abs)
  simp only [mul_one, abs_mul_abs_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  apply Real.le_sqrt_of_sq_le
  calc (∫ x in (0:ℝ)..1, |f x|) ^ 2 ≤ ∫ x in (0:ℝ)..1, f x * f x := by simpa using h
    _ = _ := intervalIntegral.integral_congr fun x _ => by simp only [sq]

/-- `|g(x)| ≤ ∫₀¹|g| + ∫₀¹|g'|` -/
lemma sup_le_L1 {g g' : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x) (hi : IntervalIntegrable g' volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |g x| ≤ (∫ y in (0:ℝ)..1, |g y|) + ∫ y in (0:ℝ)..1, |g' y| := by
  have hia : IntervalIntegrable (fun y => |g' y|) volume 0 1 := hi.abs
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → |g b - g a| ≤ ∫ y in (0:ℝ)..1, |g' y| := by
    intro a b ha hab hb
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hc.mono (Icc_subset_Icc ha hb)) (fun t ht => hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb))
    rw [← hft]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    exact intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun y => abs_nonneg _) hia
  have hpt : ∀ y ∈ Icc (0:ℝ) 1, |g x| ≤ |g y| + ∫ y in (0:ℝ)..1, |g' y| := by
    intro y hy
    rcases le_total y x with h | h
    · have := hsub hy.1 h hx.2
      have := abs_sub_abs_le_abs_sub (g x) (g y)
      linarith
    · have := hsub hx.1 h hy.2
      have := abs_sub_abs_le_abs_sub (g x) (g y)
      rw [abs_sub_comm] at this
      linarith
  have hgi : IntervalIntegrable (fun y => |g y|) volume 0 1 :=
    (hc.abs).intervalIntegrable_of_Icc zero_le_one
  have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (hgi.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hgi intervalIntegrable_const,
    intervalIntegral.integral_const] at this
  simpa using this

/-- **Sobolev embedding** `|g(x)| ≤ ‖g‖_{L²} + ‖g'‖_{L²}` on `[0,1]`. -/
lemma sup_le {g g' : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x) (hi : IntervalIntegrable g' volume 0 1)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) volume 0 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |g x| ≤ Real.sqrt (∫ y in (0:ℝ)..1, g y ^ 2) + Real.sqrt (∫ y in (0:ℝ)..1, g' y ^ 2) := by
  refine (sup_le_L1 hc hd hi hx).trans (add_le_add ?_ (L1_le_L2 hi hi2))
  exact L1_le_L2 (hc.intervalIntegrable_of_Icc zero_le_one)
    ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)

lemma ii_sq_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1) :
    IntervalIntegrable (fun x => (f x - g x) ^ 2) volume 0 1 := by
  refine ((hf2.const_mul 2).add (hg2.const_mul 2)).mono_fun'
    (((hf.sub hg).def'.aestronglyMeasurable).pow 2) (Eventually.of_forall fun x => ?_)
  simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs, abs_pow, sq_abs]
  nlinarith [sq_nonneg (f x + g x)]

lemma sq_le_two (a b : ℝ) : a ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - 2 * b)]

lemma int_sq_le {f g : ℝ → ℝ} (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hd2 : IntervalIntegrable (fun x => (f x - g x) ^ 2) volume 0 1)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1) :
    ∫ x in (0:ℝ)..1, f x ^ 2 ≤ 2 * (∫ x in (0:ℝ)..1, (f x - g x) ^ 2) + 2 * ∫ x in (0:ℝ)..1, g x ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hd2.const_mul 2) (hg2.const_mul 2)]
  exact intervalIntegral.integral_mono_on zero_le_one hf2 ((hd2.const_mul 2).add (hg2.const_mul 2))
    fun x _ => sq_le_two _ _

lemma int_sq_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _

namespace MedH4

variable (M : MedH4)

lemma cont : ContinuousOn M.q (Icc 0 1) ∧ ContinuousOn M.q1 (Icc 0 1) ∧ ContinuousOn M.q2 (Icc 0 1) ∧
    ContinuousOn M.q3 (Icc 0 1) :=
  ⟨M.qc.continuousOn, M.hc1.continuousOn, M.hc2, M.hc3⟩

lemma ii : IntervalIntegrable M.q volume 0 1 ∧ IntervalIntegrable M.q1 volume 0 1 ∧
    IntervalIntegrable M.q2 volume 0 1 ∧ IntervalIntegrable M.q3 volume 0 1 := by
  obtain ⟨a, b, c, d⟩ := M.cont
  exact ⟨a.intervalIntegrable_of_Icc zero_le_one, b.intervalIntegrable_of_Icc zero_le_one,
    c.intervalIntegrable_of_Icc zero_le_one, d.intervalIntegrable_of_Icc zero_le_one⟩

lemma ii2 : IntervalIntegrable (fun x => M.q x ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun x => M.q1 x ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun x => M.q2 x ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun x => M.q3 x ^ 2) volume 0 1 := by
  obtain ⟨a, b, c, d⟩ := M.cont
  exact ⟨(a.pow 2).intervalIntegrable_of_Icc zero_le_one, (b.pow 2).intervalIntegrable_of_Icc zero_le_one,
    (c.pow 2).intervalIntegrable_of_Icc zero_le_one, (d.pow 2).intervalIntegrable_of_Icc zero_le_one⟩

lemma nsq_nonneg : 0 ≤ M.nsq := by
  unfold nsq H4sq
  linarith [int_sq_nonneg M.q, int_sq_nonneg M.q1, int_sq_nonneg M.q2, int_sq_nonneg M.q3,
    int_sq_nonneg M.q4]

/-- `|q^{(j)}| ≤ 2‖q‖_{H⁴}` on `[0,1]`, `j ≤ 3` (Sobolev embedding `H⁴ ↪ C³`). -/
lemma sup_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |M.q x| ≤ 2 * Real.sqrt M.nsq ∧ |M.q1 x| ≤ 2 * Real.sqrt M.nsq ∧
    |M.q2 x| ≤ 2 * Real.sqrt M.nsq ∧ |M.q3 x| ≤ 2 * Real.sqrt M.nsq := by
  obtain ⟨c0, c1, c2, c3⟩ := M.cont
  obtain ⟨i0, i1, i2, i3⟩ := M.ii
  obtain ⟨j0, j1, j2, j3⟩ := M.ii2
  have le : ∀ (f : ℝ → ℝ), (∫ x in (0:ℝ)..1, f x ^ 2) ≤ M.nsq →
      Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) ≤ Real.sqrt M.nsq := fun f h => Real.sqrt_le_sqrt h
  have n0 := int_sq_nonneg M.q
  have n1 := int_sq_nonneg M.q1
  have n2 := int_sq_nonneg M.q2
  have n3 := int_sq_nonneg M.q3
  have n4 := int_sq_nonneg M.q4
  have e0 := le M.q (by unfold nsq H4sq; linarith)
  have e1 := le M.q1 (by unfold nsq H4sq; linarith)
  have e2 := le M.q2 (by unfold nsq H4sq; linarith)
  have e3 := le M.q3 (by unfold nsq H4sq; linarith)
  have e4 := le M.q4 (by unfold nsq H4sq; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sup_le c0 (fun x _ => M.hd x) i1 j1 hx; linarith
  · have := sup_le c1 M.hd2 i2 j2 hx; linarith
  · have := sup_le c2 M.hd3 i3 j3 hx; linarith
  · have := sup_le c3 M.hd4 M.i4 M.i4s hx; linarith

/-- `‖q‖²_{H⁴} ≤ 2‖q - q_ref‖²_{H⁴} + 2‖q_ref‖²_{H⁴}` -/
lemma nsq_le (r : Ref4) : M.nsq ≤ 2 * M.dist2 r + 2 * r.nsq := by
  obtain ⟨i0, i1, i2, i3⟩ := M.ii
  obtain ⟨j0, j1, j2, j3⟩ := M.ii2
  have rc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 :=
    fun h => h.intervalIntegrable_of_Icc zero_le_one
  have rc2 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) →
      IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    fun h => (h.pow 2).intervalIntegrable_of_Icc zero_le_one
  have a0 := int_sq_le j0 (ii_sq_sub i0 (rc r.c0) j0 (rc2 r.c0)) (rc2 r.c0)
  have a1 := int_sq_le j1 (ii_sq_sub i1 (rc r.c1) j1 (rc2 r.c1)) (rc2 r.c1)
  have a2 := int_sq_le j2 (ii_sq_sub i2 (rc r.c2) j2 (rc2 r.c2)) (rc2 r.c2)
  have a3 := int_sq_le j3 (ii_sq_sub i3 (rc r.c3) j3 (rc2 r.c3)) (rc2 r.c3)
  have a4 := int_sq_le M.i4s (ii_sq_sub M.i4 r.i4 M.i4s r.i4s) r.i4s
  unfold nsq dist2 Ref4.nsq H4sq
  linarith

/-- **`H⁴ ↪ C³`**: the `H⁴` class lies in the `C³` class `InZ(μ, Q)`,
`Q = 2√(2R² + 2‖q_ref‖²_{H⁴})`. -/
theorem InZH4.toInZ {μ R : ℝ} {r : Ref4} (h : M.InZH4 μ r R) :
    M.InZ μ (2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)) := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  refine ⟨h.hμ, by positivity, h.lb, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · linarith [(M.sup_bounds hx).1]
  · linarith [(M.sup_bounds hx).2.1]
  · linarith [(M.sup_bounds hx).2.2.1]
  · linarith [(M.sup_bounds hx).2.2.2]

end MedH4

/-! ### the difference of two media as interpolation data -/

/-- `h = q̃ - q` with its four derivatives -/
noncomputable def diffData (M M' : MedH4) : PaperVerify.Interp.Data where
  h0 := fun x => M'.q x - M.q x
  h1 := fun x => M'.q1 x - M.q1 x
  h2 := fun x => M'.q2 x - M.q2 x
  h3 := fun x => M'.q3 x - M.q3 x
  h4 := fun x => M'.q4 x - M.q4 x
  d0 := fun x _ => (M'.hd x).sub (M.hd x)
  d1 := fun x hx => (M'.hd2 x hx).sub (M.hd2 x hx)
  d2 := fun x hx => (M'.hd3 x hx).sub (M.hd3 x hx)
  d3 := fun x hx => (M'.hd4 x hx).sub (M.hd4 x hx)
  c0 := M'.cont.1.sub M.cont.1
  c1 := M'.cont.2.1.sub M.cont.2.1
  c2 := M'.cont.2.2.1.sub M.cont.2.2.1
  c3 := M'.cont.2.2.2.sub M.cont.2.2.2
  z0 := by simp [M.h0 0 (by simp), M'.h0 0 (by simp)]
  z1 := by simp [M.toMed.q1_zero, M'.toMed.q1_zero]
  i4 := M'.i4.sub M.i4
  i4s := ii_sq_sub M'.i4 M.i4 M'.i4s M.i4s

lemma diffData_one (M M' : MedH4) : (diffData M M').h0 1 = 0 ∧ (diffData M M').h1 1 = 0 := by
  constructor
  · simp [diffData, M.h0 1 (by simp), M'.h0 1 (by simp)]
  · simp [diffData, M.toMed.q1_one, M'.toMed.q1_one]

lemma int_sub_sq_le {f g : ℝ → ℝ} (hd2 : IntervalIntegrable (fun x => (f x - g x) ^ 2) volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1) :
    ∫ x in (0:ℝ)..1, (f x - g x) ^ 2 ≤ 2 * (∫ x in (0:ℝ)..1, f x ^ 2) + 2 * ∫ x in (0:ℝ)..1, g x ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hf2.const_mul 2) (hg2.const_mul 2)]
  exact intervalIntegral.integral_mono_on zero_le_one hd2 ((hf2.const_mul 2).add (hg2.const_mul 2))
    fun x _ => by nlinarith [sq_nonneg (f x + g x)]

lemma diffData_N4 (M M' : MedH4) : (diffData M M').N4 ≤ 2 * M'.nsq + 2 * M.nsq := by
  obtain ⟨i0, i1, i2, i3⟩ := M.ii
  obtain ⟨j0, j1, j2, j3⟩ := M.ii2
  obtain ⟨i0', i1', i2', i3'⟩ := M'.ii
  obtain ⟨j0', j1', j2', j3'⟩ := M'.ii2
  have a0 := int_sub_sq_le (ii_sq_sub i0' i0 j0' j0) j0' j0
  have a1 := int_sub_sq_le (ii_sq_sub i1' i1 j1' j1) j1' j1
  have a2 := int_sub_sq_le (ii_sq_sub i2' i2 j2' j2) j2' j2
  have a3 := int_sub_sq_le (ii_sq_sub i3' i3 j3' j3) j3' j3
  have a4 := int_sub_sq_le (ii_sq_sub M'.i4 M.i4 M'.i4s M.i4s) M'.i4s M.i4s
  unfold PaperVerify.Interp.Data.N4 MedH4.nsq H4sq
  simp only [diffData]
  linarith

/-- the `C³` constant of the class -/
noncomputable def Qr (r : Ref4) (R : ℝ) : ℝ := 2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)

/-! ### thm:ls, thm:rem, cor:rem for the `H⁴` class -/

/-- **thm:rem** for the `H⁴` class: constants depend only on `(μ₀, q_ref, R_Z)`. -/
theorem thm_rem_H4 {μ R : ℝ} {r : Ref4} (M M' : MedH4) (hZ : M.InZH4 μ r R) (hZ' : M'.InZH4 μ r R)
    (K : ℝ) :
    ∫ k in Ioc 0 K, omg k * ‖Rem M.toMed M'.toMed k‖ ^ 2 ≤ cRem μ (Qr r R) *
      (((∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) + ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2) *
        ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) :=
  (thm_rem M.toMed M'.toMed (MedH4.InZH4.toInZ M hZ) (MedH4.InZH4.toInZ M' hZ') K).2

/-- **cor:rem** for the `H⁴` class with the paper's exponent `κ = 2 - 1/s = 7/4`:
`‖R‖²_{Y} ≤ A ‖h‖^{7/2}_{L²}`, i.e. `‖R‖_{Y} ≤ √A ‖h‖^{7/4}_{L²}`. -/
theorem cor_rem_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M M' : MedH4, M.InZH4 μ r R → M'.InZH4 μ r R → ∀ K : ℝ,
      ∫ k in Ioc 0 K, omg k * ‖Rem M.toMed M'.toMed k‖ ^ 2 ≤
        A * (∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) ^ (7 / 4 : ℝ) := by
  set Q := Qr r R
  set Nb := 4 * (2 * R ^ 2 + 2 * r.nsq)
  set Kc : ℝ := (1 + 2 * (209 ^ 2 * 82)) ^ 3 * (1 + 2 * (5 * 846720 ^ 2 * 82))
  have hQ : 0 ≤ Q := by unfold Q Qr; positivity
  have hrn : 0 ≤ r.nsq := by
    unfold Ref4.nsq H4sq
    linarith [int_sq_nonneg r.r0, int_sq_nonneg r.r1, int_sq_nonneg r.r2, int_sq_nonneg r.r3,
      int_sq_nonneg r.r4]
  have hNb : 0 ≤ Nb := by positivity
  have hKc : 0 ≤ Kc := by positivity
  refine ⟨max 0 (cRem μ Q * (Nb ^ (1/4 : ℝ) + (Kc * Nb) ^ (1/4 : ℝ))), le_max_left _ _,
    fun M M' hZ hZ' K => ?_⟩
  have hC : 0 ≤ cRem μ Q := by
    have hZ1 : M.InZ μ Q := MedH4.InZH4.toInZ M hZ
    have hZ1' : M'.InZ μ Q := MedH4.InZH4.toInZ M' hZ'
    obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hNn⟩ := consts_nonneg hZ1 hZ1'
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hc0 : 0 < c0 μ Q := lt_min hμ (by positivity)
    unfold cRem cLow cSmall cLarge; positivity
  have hmain := thm_rem_H4 M M' hZ hZ' K
  set D := diffData M M'
  obtain ⟨y0, y1⟩ := diffData_one M M'
  have hI := PaperVerify.Interp.interp D y0 y1
  have hN : D.N4 ≤ Nb := by
    have a := diffData_N4 M M'
    have b := M.nsq_le r
    have b' := M'.nsq_le r
    have c := hZ.dist
    have c' := hZ'.dist
    simp only [Nb]; linarith
  -- interval vs set integrals
  have e0 : ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2 = ∫ x in (0:ℝ)..1, D.h0 x ^ 2 :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have e1 : ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2 = ∫ x in (0:ℝ)..1, D.h1 x ^ 2 :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  rw [e0, e1] at hmain; rw [e0]
  set L2 := ∫ x in (0:ℝ)..1, D.h0 x ^ 2
  set D2 := ∫ x in (0:ℝ)..1, D.h1 x ^ 2
  have hL0 : 0 ≤ L2 := int_sq_nonneg _
  have hD0 : 0 ≤ D2 := int_sq_nonneg _
  have hL2N : L2 ≤ Nb := by
    have : L2 ≤ D.N4 := by
      unfold PaperVerify.Interp.Data.N4
      linarith [int_sq_nonneg D.h1, int_sq_nonneg D.h2, int_sq_nonneg D.h3, int_sq_nonneg D.h4]
    linarith
  -- `D2 ≤ (Kc Nb)^{1/4} L2^{3/4}`
  have hD : D2 ≤ (Kc * Nb) ^ (1/4 : ℝ) * L2 ^ (3/4 : ℝ) := by
    have h4 : D2 ^ 4 ≤ ((Kc * Nb) ^ (1/4 : ℝ) * L2 ^ (3/4 : ℝ)) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((Kc * Nb) ^ (1/4 : ℝ)), ← Real.rpow_natCast (L2 ^ (3/4 : ℝ)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL0]
      have e1 : (1/4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      have e2 : (3/4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [e1, Real.rpow_one, e2, Real.rpow_natCast]
      calc D2 ^ 4 ≤ Kc * L2 ^ 3 * D.N4 := hI
        _ ≤ Kc * L2 ^ 3 * Nb := by gcongr
        _ = Kc * Nb * L2 ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hL : L2 ≤ Nb ^ (1/4 : ℝ) * L2 ^ (3/4 : ℝ) := by
    calc L2 = L2 ^ (1/4 : ℝ) * L2 ^ (3/4 : ℝ) := by
          rw [← Real.rpow_add' hL0 (by norm_num)]; norm_num
      _ ≤ Nb ^ (1/4 : ℝ) * L2 ^ (3/4 : ℝ) := by
          gcongr
  refine hmain.trans ?_
  calc cRem μ Q * ((L2 + D2) * L2)
      ≤ cRem μ Q * (((Nb ^ (1/4 : ℝ) + (Kc * Nb) ^ (1/4 : ℝ)) * L2 ^ (3/4 : ℝ)) * L2) := by
        gcongr; linarith
    _ = cRem μ Q * (Nb ^ (1/4 : ℝ) + (Kc * Nb) ^ (1/4 : ℝ)) * (L2 ^ (3/4 : ℝ) * L2 ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = cRem μ Q * (Nb ^ (1/4 : ℝ) + (Kc * Nb) ^ (1/4 : ℝ)) * L2 ^ (7/4 : ℝ) := by
        rw [← Real.rpow_add' hL0 (by norm_num)]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0 _)

/-- the perturbation `h = q₂ - q₁` -/
noncomputable def diffPert (M1 M2 : MedH4) : Pert where
  h := fun x => M2.q x - M1.q x
  h1 := fun x => M2.q1 x - M1.q1 x
  h2 := fun x => M2.q2 x - M1.q2 x
  hd := fun x => (M2.hd x).sub (M1.hd x)
  hc1 := M2.hc1.sub M1.hc1
  h0 := fun t ht => by simp [M1.h0 t ht, M2.h0 t ht]
  hd2 := fun x hx => (M2.hd2 x hx).sub (M1.hd2 x hx)
  hc2 := M2.hc2.sub M1.hc2

/-- `|h|, |h'|, |h''| ≤ 2‖h‖_{H⁴}` on `[0,1]` -/
lemma diff_sup (M1 M2 : MedH4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(diffPert M1 M2).h x| ≤ 2 * Real.sqrt (diffData M1 M2).N4 ∧
    |(diffPert M1 M2).h1 x| ≤ 2 * Real.sqrt (diffData M1 M2).N4 ∧
    |(diffPert M1 M2).h2 x| ≤ 2 * Real.sqrt (diffData M1 M2).N4 := by
  set D := diffData M1 M2
  have le : ∀ (f : ℝ → ℝ), (∫ x in (0:ℝ)..1, f x ^ 2) ≤ D.N4 →
      Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) ≤ Real.sqrt D.N4 := fun f h => Real.sqrt_le_sqrt h
  have n0 := int_sq_nonneg D.h0
  have n1 := int_sq_nonneg D.h1
  have n2 := int_sq_nonneg D.h2
  have n3 := int_sq_nonneg D.h3
  have n4 := int_sq_nonneg D.h4
  have e0 := le D.h0 (by unfold PaperVerify.Interp.Data.N4; linarith)
  have e1 := le D.h1 (by unfold PaperVerify.Interp.Data.N4; linarith)
  have e2 := le D.h2 (by unfold PaperVerify.Interp.Data.N4; linarith)
  have e3 := le D.h3 (by unfold PaperVerify.Interp.Data.N4; linarith)
  obtain ⟨i1, i2, i3⟩ : IntervalIntegrable D.h1 volume 0 1 ∧ IntervalIntegrable D.h2 volume 0 1 ∧
      IntervalIntegrable D.h3 volume 0 1 :=
    ⟨D.c1.intervalIntegrable_of_Icc zero_le_one, D.c2.intervalIntegrable_of_Icc zero_le_one,
      D.c3.intervalIntegrable_of_Icc zero_le_one⟩
  obtain ⟨-, j1, j2, j3⟩ := D.ii_sq_h
  refine ⟨?_, ?_, ?_⟩
  · have := sup_le D.c0 D.d0 i1 j1 hx
    change |D.h0 x| ≤ _; linarith
  · have := sup_le D.c1 D.d1 i2 j2 hx
    change |D.h1 x| ≤ _; linarith
  · have := sup_le D.c2 D.d2 i3 j3 hx
    change |D.h2 x| ≤ _; linarith

/-- **thm:ls** for the `H⁴` class, in the form (A1) of the paper:
`‖h‖_{L²} ≤ C_s ‖DF(q)h‖_{Y} + C k^{-3/2} ‖h‖_{H⁴}` for `h = q₂ - q₁`, `q, q₁, q₂ ∈ Z`, with
`C_s, C` depending only on `(μ₀, q_ref, R_Z)`. -/
theorem thm_ls_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs C : ℝ, 0 ≤ Cs ∧ 0 ≤ C ∧ ∀ M M1 M2 : MedH4, M.InZH4 μ r R → M1.InZH4 μ r R →
      M2.InZH4 μ r R → ∀ kn : ℝ, 1 ≤ kn →
      Real.sqrt (∫ x in (0:ℝ)..1, (M2.q x - M1.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..kn, ‖DF M.q (fun x => M2.q x - M1.q x) k‖ ^ 2 / k ^ 2) +
          C * kn ^ (-(3:ℝ) / 2) * Real.sqrt (diffData M1 M2).N4 := by
  have hQ : 0 ≤ Qr r R := by unfold Qr; positivity
  obtain ⟨Cs, C, hCs, hC, H⟩ := Med.thm_ls_unif hμ hQ
  refine ⟨Cs, 2 * C, hCs, by positivity, fun M M1 M2 hZ _ _ kn hkn => ?_⟩
  have hZ1 : M.InZ μ (Qr r R) := MedH4.InZH4.toInZ M hZ
  have := H M.toMed hZ1 (diffPert M1 M2) (2 * Real.sqrt (diffData M1 M2).N4)
    (fun x hx => diff_sup M1 M2 hx) kn hkn
  calc _ ≤ _ := this
    _ = _ := by simp only [diffPert]; ring

end PaperVerify.RLM
