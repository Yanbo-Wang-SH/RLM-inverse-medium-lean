import PaperVerify.IM2FracB
import PaperVerify.IM2ClassG

/-! # non-integer `s > 4` — the class `Z` for `s = p + 4 + σ` with a weak top
derivative

A tower `D₀, …, D_{p+4}`: `D_j` continuous on `[0,1]` for `j ≤ p + 3`, `D_{j+1} = D_j'` on `(0,1)`
for `j ≤ p + 2`, `D_{p+4} ∈ L²` measurable with `D_{p+3}(y) - D_{p+3}(x) = ∫_x^y D_{p+4}` and
`[D_{p+4}]_σ < ∞`; `‖·‖²_{H^s} = Σ_{j ≤ p+4} ∫₀¹ D_j² + [D_{p+4}]²_σ`.  No continuity of the top
derivative is required, so the class is the `H^s` ball also for `σ ≤ 1/2`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

/-- a tower of derivatives up to order `p + 4` -/
structure TowV (p : ℕ) (σ : ℝ) where
  D : ℕ → ℝ → ℝ
  dD : ∀ j, j < p + 3 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x
  wTop : WDer (D (p + 3)) (D (p + 4)) 0 1
  cD : ∀ j, j ≤ p + 3 → ContinuousOn (D j) (Icc 0 1)
  mTop : Measurable (D (p + 4))
  iTop : IntervalIntegrable (D (p + 4)) volume 0 1
  iTop2 : IntervalIntegrable (fun x => D (p + 4) x ^ 2) volume 0 1
  fin : Sem σ (D (p + 4)) 0 1 ≠ ⊤

namespace TowV

variable {p : ℕ} {σ : ℝ}

lemma ii (T : TowV p σ) {j : ℕ} (hj : j ≤ p + 4) : IntervalIntegrable (T.D j) volume 0 1 := by
  rcases Nat.lt_or_ge j (p + 4) with h | h
  · exact (T.cD j (by omega)).intervalIntegrable_of_Icc zero_le_one
  · have e : j = p + 4 := by omega
    rw [e]; exact T.iTop

lemma ii2 (T : TowV p σ) {j : ℕ} (hj : j ≤ p + 4) :
    IntervalIntegrable (fun x => T.D j x ^ 2) volume 0 1 := by
  rcases Nat.lt_or_ge j (p + 4) with h | h
  · exact (psq (T.cD j (by omega))).intervalIntegrable_of_Icc zero_le_one
  · have e : j = p + 4 := by omega
    rw [e]; exact T.iTop2

/-- `‖·‖²_{H^s}` -/
noncomputable def nsq (T : TowV p σ) : ℝ :=
  (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, T.D j x ^ 2) + (Sem σ (T.D (p + 4)) 0 1).toReal

lemma sum_nonneg (T : TowV p σ) : 0 ≤ ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, T.D j x ^ 2 :=
  Finset.sum_nonneg fun j _ => int_sq_nonneg (T.D j)

lemma nsq_nonneg (T : TowV p σ) : 0 ≤ T.nsq :=
  add_nonneg T.sum_nonneg ENNReal.toReal_nonneg

lemma term_le (T : TowV p σ) {j : ℕ} (hj : j ≤ p + 4) : ∫ x in (0:ℝ)..1, T.D j x ^ 2 ≤ T.nsq := by
  have h := Finset.single_le_sum (f := fun j => ∫ x in (0:ℝ)..1, T.D j x ^ 2)
    (s := Finset.range (p + 5)) (a := j) (fun i _ => int_sq_nonneg (T.D i))
    (Finset.mem_range.2 (by omega))
  have h2 : (0:ℝ) ≤ (Sem σ (T.D (p + 4)) 0 1).toReal := ENNReal.toReal_nonneg
  unfold nsq
  linarith

lemma sem_le (T : TowV p σ) : (Sem σ (T.D (p + 4)) 0 1).toReal ≤ T.nsq := by
  unfold nsq; linarith [T.sum_nonneg]

/-- `T' - T` -/
noncomputable def sub (T T' : TowV p σ) : TowV p σ where
  D := fun j x => T'.D j x - T.D j x
  dD := fun j hj x hx => (T'.dD j hj x hx).sub (T.dD j hj x hx)
  wTop := WDer.sub T'.wTop T.wTop T'.iTop T.iTop
  cD := fun j hj => (T'.cD j hj).sub (T.cD j hj)
  mTop := T'.mTop.sub T.mTop
  iTop := T'.iTop.sub T.iTop
  iTop2 := ii_sq_sub T'.iTop T.iTop T'.iTop2 T.iTop2
  fin := (Sem_toReal_leM (h := fun x => -T.D (p + 4) x) T'.mTop T.mTop.neg T'.fin
    (by rw [Sem_neg]; exact T.fin) (F := fun x => T'.D (p + 4) x - T.D (p + 4) x)
    (fun x => by ring)).1

lemma add_le (A B C : TowV p σ) (h : ∀ j x, C.D j x = A.D j x + B.D j x) :
    C.nsq ≤ 2 * A.nsq + 2 * B.nsq := by
  have hs : ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, C.D j x ^ 2 ≤
      2 * (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, A.D j x ^ 2) +
        2 * ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, B.D j x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ p + 4 := by have := Finset.mem_range.1 hj; omega
    have e : ∫ x in (0:ℝ)..1, C.D j x ^ 2 = ∫ x in (0:ℝ)..1, (A.D j x + B.D j x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by simp only [h]
    rw [e]
    exact int_add_sq_leL (A.ii2 hj') (B.ii2 hj') (by simpa only [h] using C.ii2 hj')
  have hS := (Sem_toReal_leM A.mTop B.mTop A.fin B.fin (F := C.D (p + 4))
    (fun x => h (p + 4) x)).2
  unfold nsq
  linarith

lemma sub_le (A B C : TowV p σ) (h : ∀ j x, C.D j x = A.D j x - B.D j x) :
    C.nsq ≤ 2 * A.nsq + 2 * B.nsq := by
  have hs : ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, C.D j x ^ 2 ≤
      2 * (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, A.D j x ^ 2) +
        2 * ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, B.D j x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ p + 4 := by have := Finset.mem_range.1 hj; omega
    have e : ∫ x in (0:ℝ)..1, C.D j x ^ 2 = ∫ x in (0:ℝ)..1, (A.D j x + -B.D j x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by simp only [h, sub_eq_add_neg]
    have e2 : ∫ x in (0:ℝ)..1, (-B.D j x) ^ 2 = ∫ x in (0:ℝ)..1, B.D j x ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by simp only [neg_sq]
    rw [e, ← e2]
    exact int_add_sq_leL (A.ii2 hj') (by simpa only [neg_sq] using B.ii2 hj')
      (by simpa only [h, sub_eq_add_neg] using C.ii2 hj')
  have hS := (Sem_toReal_leM (h := fun x => -B.D (p + 4) x) A.mTop B.mTop.neg A.fin
    (by rw [Sem_neg]; exact B.fin) (F := C.D (p + 4))
    (fun x => by rw [h (p + 4) x]; ring)).2
  rw [Sem_neg] at hS
  unfold nsq
  linarith

lemma nsq_le' (T T' : TowV p σ) : T'.nsq ≤ 2 * (sub T T').nsq + 2 * T.nsq :=
  add_le (sub T T') T T' fun j x => by
    show T'.D j x = (T'.D j x - T.D j x) + T.D j x
    ring

lemma sub_nsq_le (T T' : TowV p σ) : (sub T T').nsq ≤ 2 * T'.nsq + 2 * T.nsq :=
  sub_le T' T (sub T T') fun _ _ => rfl

/-- `|D_j| ≤ 2 ‖·‖_{H^s}` for `j < p + 4` -/
lemma sup_tow (T : TowV p σ) {j : ℕ} (hj : j < p + 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |T.D j x| ≤ 2 * Real.sqrt T.nsq := by
  have a := Real.sqrt_le_sqrt (T.term_le (j := j) (by omega))
  have b := Real.sqrt_le_sqrt (T.term_le (j := j + 1) (by omega))
  rcases Nat.lt_or_ge j (p + 3) with h | h
  · have h := sup_le (T.cD j (by omega)) (T.dD j h) (T.ii (j := j + 1) (by omega))
      (T.ii2 (j := j + 1) (by omega)) hx
    linarith
  · have e : j = p + 3 := by omega
    subst e
    have h := sup_leW (T.cD (p + 3) le_rfl) T.wTop T.iTop T.iTop2 hx
    linarith

end TowV

/-- a medium of the class `H^s`, `s = p + 4 + σ` -/
structure MedV (p : ℕ) (σ : ℝ) extends Med where
  T : TowV p σ
  e0 : T.D 0 = q
  e1 : T.D 1 = q1
  e2 : T.D 2 = q2
  e3 : T.D 3 = q3

/-- the reference function is a tower -/
abbrev RefV (p : ℕ) (σ : ℝ) := TowV p σ

/-- the radius for the `C³` class -/
noncomputable def QrV {p : ℕ} {σ : ℝ} (r : RefV p σ) (R : ℝ) : ℝ :=
  2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)

/-- a bound for the `H^s` diameter of the class -/
noncomputable def MbV {p : ℕ} {σ : ℝ} (r : RefV p σ) (R : ℝ) : ℝ :=
  Real.sqrt (4 * (2 * R ^ 2 + 2 * r.nsq))

namespace MedV

variable {p : ℕ} {σ : ℝ} (M : MedV p σ)

/-- `‖q - q_ref‖²_{H^s}` -/
noncomputable def dist2 (r : RefV p σ) : ℝ := (TowV.sub r M.T).nsq

/-- `‖q‖²_{H^s}` -/
noncomputable def nsq : ℝ := M.T.nsq

/-- the class `Z` -/
structure InZV (μ : ℝ) (r : RefV p σ) (R : ℝ) : Prop where
  hμ : 0 < μ
  lb : ∀ x, μ ≤ 1 + M.q x
  dist : M.dist2 r ≤ R ^ 2

lemma nsq_le (r : RefV p σ) : M.nsq ≤ 2 * M.dist2 r + 2 * r.nsq := TowV.nsq_le' r M.T

theorem InZV.toInZ {μ R : ℝ} {r : RefV p σ} (h : M.InZV μ r R) : M.InZ μ (QrV r R) := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  have hb : ∀ {j : ℕ}, j < p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |M.T.D j x| ≤ QrV r R := fun hj x hx => by
    have := M.T.sup_tow hj hx
    unfold QrV
    show |M.T.D _ x| ≤ 2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)
    have e : M.T.nsq = M.nsq := rfl
    rw [e] at this
    linarith
  refine ⟨h.hμ, by unfold QrV; positivity, h.lb, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have := hb (j := 0) (by omega) x hx; rwa [M.e0] at this
  · have := hb (j := 1) (by omega) x hx; rwa [M.e1] at this
  · have := hb (j := 2) (by omega) x hx; rwa [M.e2] at this
  · have := hb (j := 3) (by omega) x hx; rwa [M.e3] at this

end MedV

section diff

variable {p : ℕ} {σ : ℝ}

/-- `‖q̃ - q‖²_{H^s}` -/
noncomputable def diffNV (M M' : MedV p σ) : ℝ := (TowV.sub M.T M'.T).nsq

lemma diffNV_nonneg (M M' : MedV p σ) : 0 ≤ diffNV M M' := TowV.nsq_nonneg _

lemma diffNV_le (M M' : MedV p σ) : diffNV M M' ≤ 2 * M'.nsq + 2 * M.nsq :=
  TowV.sub_nsq_le M.T M'.T

lemma diffNV_le_MbV {μ R : ℝ} {r : RefV p σ} {M M' : MedV p σ} (hZ : M.InZV μ r R)
    (hZ' : M'.InZV μ r R) : diffNV M M' ≤ MbV r R ^ 2 := by
  have a := diffNV_le M M'
  have b := M.nsq_le r
  have b' := M'.nsq_le r
  have c := hZ.dist
  have c' := hZ'.dist
  rw [MbV, Real.sq_sqrt (by have := r.nsq_nonneg; positivity)]
  linarith

lemma subD0V (M M' : MedV p σ) : (TowV.sub M.T M'.T).D 0 = fun x => M'.q x - M.q x := by
  funext x
  show M'.T.D 0 x - M.T.D 0 x = _
  rw [M'.e0, M.e0]

lemma subD1V (M M' : MedV p σ) : (TowV.sub M.T M'.T).D 1 = fun x => M'.q1 x - M.q1 x := by
  funext x
  show M'.T.D 1 x - M.T.D 1 x = _
  rw [M'.e1, M.e1]

end diff

end PaperVerify.IM2

#print axioms PaperVerify.IM2.MedV.InZV.toInZ
