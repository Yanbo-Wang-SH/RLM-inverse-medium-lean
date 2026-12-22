import PaperVerify.IM2Interp2b
import PaperVerify.IM2ClassG

/-! # integer `s ≥ 5` — the class `Z` for `s = p + 5`

A tower `D₀, …, D_{p+5}`: `D_j` continuous on `[0,1]` for `j ≤ p + 4`, `D_{j+1} = D_j'` on
`(0,1)`, `D_{p+5} ∈ L²`; `‖·‖²_{H^s} = Σ_{j ≤ p+5} ∫₀¹ D_j²`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma int_add_sq_leL {u v : ℝ → ℝ} (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1)
    (huv : IntervalIntegrable (fun x => (u x + v x) ^ 2) volume 0 1) :
    ∫ x in (0:ℝ)..1, (u x + v x) ^ 2 ≤
      2 * (∫ x in (0:ℝ)..1, u x ^ 2) + 2 * ∫ x in (0:ℝ)..1, v x ^ 2 := by
  have i1 : IntervalIntegrable (fun x => 2 * u x ^ 2) volume 0 1 := hu2.const_mul 2
  have i2 : IntervalIntegrable (fun x => 2 * v x ^ 2) volume 0 1 := hv2.const_mul 2
  have h := intervalIntegral.integral_mono_on zero_le_one huv (i1.add i2) fun x _ => by
    show (u x + v x) ^ 2 ≤ 2 * u x ^ 2 + 2 * v x ^ 2
    nlinarith [sq_nonneg (u x - v x)]
  rwa [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h

/-- a tower of derivatives up to order `p + 5`, top level in `L²` -/
structure TowI (p : ℕ) where
  D : ℕ → ℝ → ℝ
  dD : ∀ j, j < p + 5 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x
  cD : ∀ j, j ≤ p + 4 → ContinuousOn (D j) (Icc 0 1)
  iTop : IntervalIntegrable (D (p + 5)) volume 0 1
  iTop2 : IntervalIntegrable (fun x => D (p + 5) x ^ 2) volume 0 1

namespace TowI

variable {p : ℕ}

lemma ii (T : TowI p) {j : ℕ} (hj : j ≤ p + 5) : IntervalIntegrable (T.D j) volume 0 1 := by
  rcases Nat.lt_or_ge j (p + 5) with h | h
  · exact (T.cD j (by omega)).intervalIntegrable_of_Icc zero_le_one
  · have e : j = p + 5 := by omega
    rw [e]; exact T.iTop

lemma ii2 (T : TowI p) {j : ℕ} (hj : j ≤ p + 5) :
    IntervalIntegrable (fun x => T.D j x ^ 2) volume 0 1 := by
  rcases Nat.lt_or_ge j (p + 5) with h | h
  · exact (psq (T.cD j (by omega))).intervalIntegrable_of_Icc zero_le_one
  · have e : j = p + 5 := by omega
    rw [e]; exact T.iTop2

/-- `‖·‖²_{H^s}` -/
noncomputable def nsq (T : TowI p) : ℝ :=
  ∑ j ∈ Finset.range (p + 6), ∫ x in (0:ℝ)..1, T.D j x ^ 2

lemma nsq_nonneg (T : TowI p) : 0 ≤ T.nsq :=
  Finset.sum_nonneg fun j _ => int_sq_nonneg (T.D j)

lemma term_le (T : TowI p) {j : ℕ} (hj : j ≤ p + 5) : ∫ x in (0:ℝ)..1, T.D j x ^ 2 ≤ T.nsq :=
  Finset.single_le_sum (f := fun j => ∫ x in (0:ℝ)..1, T.D j x ^ 2)
    (s := Finset.range (p + 6)) (a := j) (fun i _ => int_sq_nonneg (T.D i))
    (Finset.mem_range.2 (by omega))

lemma XB_le (T : TowI p) :
    (∫ x in (0:ℝ)..1, T.D 0 x ^ 2) + (∫ x in (0:ℝ)..1, T.D (p + 5) x ^ 2) ≤ T.nsq := by
  have h := Finset.single_le_sum (f := fun j => ∫ x in (0:ℝ)..1, T.D j x ^ 2)
    (s := Finset.range (p + 5)) (a := 0) (fun i _ => int_sq_nonneg (T.D i))
    (Finset.mem_range.2 (by omega))
  unfold nsq
  rw [Finset.sum_range_succ]
  linarith

/-- `T' - T` -/
noncomputable def sub (T T' : TowI p) : TowI p where
  D := fun j x => T'.D j x - T.D j x
  dD := fun j hj x hx => (T'.dD j hj x hx).sub (T.dD j hj x hx)
  cD := fun j hj => (T'.cD j hj).sub (T.cD j hj)
  iTop := T'.iTop.sub T.iTop
  iTop2 := ii_sq_sub T'.iTop T.iTop T'.iTop2 T.iTop2

lemma add_le (A B C : TowI p) (h : ∀ j x, C.D j x = A.D j x + B.D j x) :
    C.nsq ≤ 2 * A.nsq + 2 * B.nsq := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ p + 5 := by have := Finset.mem_range.1 hj; omega
  have e : ∫ x in (0:ℝ)..1, C.D j x ^ 2 = ∫ x in (0:ℝ)..1, (A.D j x + B.D j x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [h]
  rw [e]
  exact int_add_sq_leL (A.ii2 hj') (B.ii2 hj') (by simpa only [h] using C.ii2 hj')

lemma sub_le (A B C : TowI p) (h : ∀ j x, C.D j x = A.D j x - B.D j x) :
    C.nsq ≤ 2 * A.nsq + 2 * B.nsq := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ p + 5 := by have := Finset.mem_range.1 hj; omega
  have e : ∫ x in (0:ℝ)..1, C.D j x ^ 2 = ∫ x in (0:ℝ)..1, (A.D j x + -B.D j x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [h, sub_eq_add_neg]
  have e2 : ∫ x in (0:ℝ)..1, (-B.D j x) ^ 2 = ∫ x in (0:ℝ)..1, B.D j x ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [neg_sq]
  rw [e, ← e2]
  exact int_add_sq_leL (A.ii2 hj') (by simpa only [neg_sq] using B.ii2 hj')
    (by simpa only [h, sub_eq_add_neg] using C.ii2 hj')

lemma nsq_le' (T T' : TowI p) : T'.nsq ≤ 2 * (sub T T').nsq + 2 * T.nsq :=
  add_le (sub T T') T T' fun j x => by
    show T'.D j x = (T'.D j x - T.D j x) + T.D j x
    ring

lemma sub_nsq_le (T T' : TowI p) : (sub T T').nsq ≤ 2 * T'.nsq + 2 * T.nsq :=
  sub_le T' T (sub T T') fun _ _ => rfl

/-- `|D_j| ≤ 2 ‖·‖_{H^s}` for `j < p + 5` -/
lemma sup_tow (T : TowI p) {j : ℕ} (hj : j < p + 5) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |T.D j x| ≤ 2 * Real.sqrt T.nsq := by
  have h := sup_le (T.cD j (by omega)) (T.dD j hj) (T.ii (j := j + 1) (by omega))
    (T.ii2 (j := j + 1) (by omega)) hx
  have a := Real.sqrt_le_sqrt (T.term_le (j := j) (by omega))
  have b := Real.sqrt_le_sqrt (T.term_le (j := j + 1) (by omega))
  linarith

end TowI

/-- the interpolation inequality on towers, `s = p + 5` -/
lemma interp_I (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : TowI p,
    ∫ x in (0:ℝ)..1, T.D 1 x ^ 2 ≤
      C * (∫ x in (0:ℝ)..1, T.D 0 x ^ 2) ^ (1 - 1 / ((p:ℝ) + 5)) *
        ((∫ x in (0:ℝ)..1, T.D 0 x ^ 2) + ∫ x in (0:ℝ)..1, T.D (p + 5) x ^ 2) ^
          (1 / ((p:ℝ) + 5)) := by
  obtain ⟨C, hC, H⟩ := interp_towerI (p + 3)
  refine ⟨C, hC, fun T => ?_⟩
  have h := H T.D (fun j hj => T.cD j (by omega)) (fun j hj => T.dD j (by omega)) T.iTop T.iTop2
  have e : (((p + 3 : ℕ) : ℝ) + 2) = (p:ℝ) + 5 := by push_cast; ring
  rw [e] at h
  exact h

/-- a medium of the class `H^s`, `s = p + 5` -/
structure MedI (p : ℕ) extends Med where
  T : TowI p
  e0 : T.D 0 = q
  e1 : T.D 1 = q1
  e2 : T.D 2 = q2
  e3 : T.D 3 = q3

/-- the reference function is a tower -/
abbrev RefI (p : ℕ) := TowI p

/-- the radius for the `C³` class -/
noncomputable def QrI {p : ℕ} (r : RefI p) (R : ℝ) : ℝ :=
  2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)

/-- a bound for the `H^s` diameter of the class -/
noncomputable def MbI {p : ℕ} (r : RefI p) (R : ℝ) : ℝ :=
  Real.sqrt (4 * (2 * R ^ 2 + 2 * r.nsq))

namespace MedI

variable {p : ℕ} (M : MedI p)

/-- `‖q - q_ref‖²_{H^s}` -/
noncomputable def dist2 (r : RefI p) : ℝ := (TowI.sub r M.T).nsq

/-- `‖q‖²_{H^s}` -/
noncomputable def nsq : ℝ := M.T.nsq

/-- the class `Z` -/
structure InZI (μ : ℝ) (r : RefI p) (R : ℝ) : Prop where
  hμ : 0 < μ
  lb : ∀ x, μ ≤ 1 + M.q x
  dist : M.dist2 r ≤ R ^ 2

lemma nsq_le (r : RefI p) : M.nsq ≤ 2 * M.dist2 r + 2 * r.nsq := TowI.nsq_le' r M.T

theorem InZI.toInZ {μ R : ℝ} {r : RefI p} (h : M.InZI μ r R) : M.InZ μ (QrI r R) := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  have hb : ∀ {j : ℕ}, j < p + 5 → ∀ x ∈ Icc (0:ℝ) 1, |M.T.D j x| ≤ QrI r R := fun hj x hx => by
    have := M.T.sup_tow hj hx
    unfold QrI
    show |M.T.D _ x| ≤ 2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)
    have e : M.T.nsq = M.nsq := rfl
    rw [e] at this
    linarith
  refine ⟨h.hμ, by unfold QrI; positivity, h.lb, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have := hb (j := 0) (by omega) x hx; rwa [M.e0] at this
  · have := hb (j := 1) (by omega) x hx; rwa [M.e1] at this
  · have := hb (j := 2) (by omega) x hx; rwa [M.e2] at this
  · have := hb (j := 3) (by omega) x hx; rwa [M.e3] at this

end MedI

section diff

variable {p : ℕ}

/-- `‖q̃ - q‖²_{H^s}` -/
noncomputable def diffNI (M M' : MedI p) : ℝ := (TowI.sub M.T M'.T).nsq

lemma diffNI_nonneg (M M' : MedI p) : 0 ≤ diffNI M M' := TowI.nsq_nonneg _

lemma diffNI_le (M M' : MedI p) : diffNI M M' ≤ 2 * M'.nsq + 2 * M.nsq :=
  TowI.sub_nsq_le M.T M'.T

lemma diffNI_le_MbI {μ R : ℝ} {r : RefI p} {M M' : MedI p} (hZ : M.InZI μ r R)
    (hZ' : M'.InZI μ r R) : diffNI M M' ≤ MbI r R ^ 2 := by
  have a := diffNI_le M M'
  have b := M.nsq_le r
  have b' := M'.nsq_le r
  have c := hZ.dist
  have c' := hZ'.dist
  rw [MbI, Real.sq_sqrt (by have := r.nsq_nonneg; positivity)]
  linarith

lemma subD0I (M M' : MedI p) : (TowI.sub M.T M'.T).D 0 = fun x => M'.q x - M.q x := by
  funext x
  show M'.T.D 0 x - M.T.D 0 x = _
  rw [M'.e0, M.e0]

lemma subD1I (M M' : MedI p) : (TowI.sub M.T M'.T).D 1 = fun x => M'.q1 x - M.q1 x := by
  funext x
  show M'.T.D 1 x - M.T.D 1 x = _
  rw [M'.e1, M.e1]

end diff

end PaperVerify.IM2

#print axioms PaperVerify.IM2.MedI.InZI.toInZ
#print axioms PaperVerify.IM2.interp_I
