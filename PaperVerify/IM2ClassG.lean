import PaperVerify.IM2Interp2
import PaperVerify.IM2Step
import PaperVerify.RLMH4

/-! # `s > 4` — the class `Z` for `s = p + 4 + σ` (`p ∈ ℕ`, `0 ≤ σ`)

A tower `D₀, …, D_{p+4}` of derivatives, continuous on `[0,1]`, with
`‖·‖²_{H^s} = Σ_j ∫₀¹ D_j² + [D_{p+4}]²_σ`.  A medium of the class is a `Med` whose
`q, q', q'', q'''` are the first four levels of such a tower. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma psq {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun x => f x ^ 2) s := by
  simp only [sq]; exact hf.mul hf

lemma int_add_sq_le {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1)) :
    ∫ x in (0:ℝ)..1, (u x + v x) ^ 2 ≤
      2 * (∫ x in (0:ℝ)..1, u x ^ 2) + 2 * ∫ x in (0:ℝ)..1, v x ^ 2 := by
  have i1 : IntervalIntegrable (fun x => 2 * u x ^ 2) volume 0 1 :=
    (continuousOn_const.mul (psq hu)).intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable (fun x => 2 * v x ^ 2) volume 0 1 :=
    (continuousOn_const.mul (psq hv)).intervalIntegrable_of_Icc zero_le_one
  have i0 : IntervalIntegrable (fun x => (u x + v x) ^ 2) volume 0 1 :=
    (psq (hu.add hv)).intervalIntegrable_of_Icc zero_le_one
  have h := intervalIntegral.integral_mono_on zero_le_one i0 (i1.add i2) fun x _ => by
    show (u x + v x) ^ 2 ≤ 2 * u x ^ 2 + 2 * v x ^ 2
    nlinarith [sq_nonneg (u x - v x)]
  rwa [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h

/-- a tower of derivatives up to order `p + 4` -/
structure TowG (p : ℕ) (σ : ℝ) where
  D : ℕ → ℝ → ℝ
  dD : ∀ j, j < p + 4 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x
  cD : ∀ j, j ≤ p + 4 → ContinuousOn (D j) (Icc 0 1)
  cTop : Continuous (D (p + 4))
  fin : Sem σ (D (p + 4)) 0 1 ≠ ⊤

namespace TowG

variable {p : ℕ} {σ : ℝ}

/-- `‖·‖²_{H^s}` -/
noncomputable def nsq (T : TowG p σ) : ℝ :=
  (∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, T.D j x ^ 2) + (Sem σ (T.D (p + 4)) 0 1).toReal

lemma sum_nonneg (T : TowG p σ) : 0 ≤ ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, T.D j x ^ 2 :=
  Finset.sum_nonneg fun j _ => int_sq_nonneg (T.D j)

lemma nsq_nonneg (T : TowG p σ) : 0 ≤ T.nsq :=
  add_nonneg T.sum_nonneg ENNReal.toReal_nonneg

lemma term_le (T : TowG p σ) {j : ℕ} (hj : j ≤ p + 4) : ∫ x in (0:ℝ)..1, T.D j x ^ 2 ≤ T.nsq := by
  have h := Finset.single_le_sum (f := fun j => ∫ x in (0:ℝ)..1, T.D j x ^ 2)
    (s := Finset.range (p + 5)) (a := j) (fun i _ => int_sq_nonneg (T.D i))
    (Finset.mem_range.2 (by omega))
  have h2 : (0:ℝ) ≤ (Sem σ (T.D (p + 4)) 0 1).toReal := ENNReal.toReal_nonneg
  unfold nsq
  linarith

lemma sem_le (T : TowG p σ) : (Sem σ (T.D (p + 4)) 0 1).toReal ≤ T.nsq := by
  unfold nsq; linarith [T.sum_nonneg]

/-- `T' - T` -/
noncomputable def sub (T T' : TowG p σ) : TowG p σ where
  D := fun j x => T'.D j x - T.D j x
  dD := fun j hj x hx => (T'.dD j hj x hx).sub (T.dD j hj x hx)
  cD := fun j hj => (T'.cD j hj).sub (T.cD j hj)
  cTop := T'.cTop.sub T.cTop
  fin := (Sem_toReal_le (h := fun x => -T.D (p + 4) x) T'.cTop T.cTop.neg T'.fin
    (by rw [Sem_neg]; exact T.fin) (F := fun x => T'.D (p + 4) x - T.D (p + 4) x)
    (fun x => by ring)).1

lemma add_le (A B C : TowG p σ) (h : ∀ j x, C.D j x = A.D j x + B.D j x) :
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
    exact int_add_sq_le (A.cD j hj') (B.cD j hj')
  have hS := (Sem_toReal_le A.cTop B.cTop A.fin B.fin (F := C.D (p + 4))
    (fun x => h (p + 4) x)).2
  unfold nsq
  linarith

lemma sub_le (A B C : TowG p σ) (h : ∀ j x, C.D j x = A.D j x - B.D j x) :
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
    exact int_add_sq_le (A.cD j hj') (B.cD j hj').neg
  have hS := (Sem_toReal_le (h := fun x => -B.D (p + 4) x) A.cTop B.cTop.neg A.fin
    (by rw [Sem_neg]; exact B.fin) (F := C.D (p + 4))
    (fun x => by rw [h (p + 4) x]; ring)).2
  rw [Sem_neg] at hS
  unfold nsq
  linarith

lemma nsq_le' (T T' : TowG p σ) : T'.nsq ≤ 2 * (sub T T').nsq + 2 * T.nsq :=
  add_le (sub T T') T T' fun j x => by
    show T'.D j x = (T'.D j x - T.D j x) + T.D j x
    ring

lemma sub_nsq_le (T T' : TowG p σ) : (sub T T').nsq ≤ 2 * T'.nsq + 2 * T.nsq :=
  sub_le T' T (sub T T') fun _ _ => rfl

/-- `|D_j| ≤ 2 ‖·‖_{H^s}` for `j < p + 4` -/
lemma sup_tow (T : TowG p σ) {j : ℕ} (hj : j < p + 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |T.D j x| ≤ 2 * Real.sqrt T.nsq := by
  have h := sup_le (T.cD j hj.le) (T.dD j hj)
    ((T.cD (j + 1) (by omega)).intervalIntegrable_of_Icc zero_le_one)
    ((psq (T.cD (j + 1) (by omega))).intervalIntegrable_of_Icc zero_le_one) hx
  have a := Real.sqrt_le_sqrt (T.term_le hj.le)
  have b := Real.sqrt_le_sqrt (T.term_le (j := j + 1) (by omega))
  linarith

end TowG

/-- a medium of the class `H^s`, `s = p + 4 + σ` -/
structure MedG (p : ℕ) (σ : ℝ) extends Med where
  T : TowG p σ
  e0 : T.D 0 = q
  e1 : T.D 1 = q1
  e2 : T.D 2 = q2
  e3 : T.D 3 = q3

/-- the reference function is a tower -/
abbrev RefG (p : ℕ) (σ : ℝ) := TowG p σ

/-- the radius for the `C³` class -/
noncomputable def QrG {p : ℕ} {σ : ℝ} (r : RefG p σ) (R : ℝ) : ℝ :=
  2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)

/-- a bound for the `H^s` diameter of the class -/
noncomputable def MbG {p : ℕ} {σ : ℝ} (r : RefG p σ) (R : ℝ) : ℝ :=
  Real.sqrt (4 * (2 * R ^ 2 + 2 * r.nsq))

namespace MedG

variable {p : ℕ} {σ : ℝ} (M : MedG p σ)

/-- `‖q - q_ref‖²_{H^s}` -/
noncomputable def dist2 (r : RefG p σ) : ℝ := (TowG.sub r M.T).nsq

/-- `‖q‖²_{H^s}` -/
noncomputable def nsq : ℝ := M.T.nsq

/-- the class `Z` -/
structure InZG (μ : ℝ) (r : RefG p σ) (R : ℝ) : Prop where
  hμ : 0 < μ
  lb : ∀ x, μ ≤ 1 + M.q x
  dist : M.dist2 r ≤ R ^ 2

lemma nsq_le (r : RefG p σ) : M.nsq ≤ 2 * M.dist2 r + 2 * r.nsq := TowG.nsq_le' r M.T

theorem InZG.toInZ {μ R : ℝ} {r : RefG p σ} (h : M.InZG μ r R) : M.InZ μ (QrG r R) := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  have hb : ∀ {j : ℕ}, j < p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |M.T.D j x| ≤ QrG r R := fun hj x hx => by
    have := M.T.sup_tow hj hx
    unfold QrG
    show |M.T.D _ x| ≤ 2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)
    have e : M.T.nsq = M.nsq := rfl
    rw [e] at this
    linarith
  refine ⟨h.hμ, by unfold QrG; positivity, h.lb, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have := hb (j := 0) (by omega) x hx; rwa [M.e0] at this
  · have := hb (j := 1) (by omega) x hx; rwa [M.e1] at this
  · have := hb (j := 2) (by omega) x hx; rwa [M.e2] at this
  · have := hb (j := 3) (by omega) x hx; rwa [M.e3] at this

end MedG

section diff

variable {p : ℕ} {σ : ℝ}

/-- `‖q̃ - q‖²_{H^s}` -/
noncomputable def diffNG (M M' : MedG p σ) : ℝ := (TowG.sub M.T M'.T).nsq

lemma diffNG_nonneg (M M' : MedG p σ) : 0 ≤ diffNG M M' := TowG.nsq_nonneg _

lemma diffNG_le (M M' : MedG p σ) : diffNG M M' ≤ 2 * M'.nsq + 2 * M.nsq :=
  TowG.sub_nsq_le M.T M'.T

lemma diffNG_le_MbG {μ R : ℝ} {r : RefG p σ} {M M' : MedG p σ} (hZ : M.InZG μ r R)
    (hZ' : M'.InZG μ r R) : diffNG M M' ≤ MbG r R ^ 2 := by
  have a := diffNG_le M M'
  have b := M.nsq_le r
  have b' := M'.nsq_le r
  have c := hZ.dist
  have c' := hZ'.dist
  rw [MbG, Real.sq_sqrt (by have := r.nsq_nonneg; positivity)]
  linarith

lemma subD0 (M M' : MedG p σ) : (TowG.sub M.T M'.T).D 0 = fun x => M'.q x - M.q x := by
  funext x
  show M'.T.D 0 x - M.T.D 0 x = _
  rw [M'.e0, M.e0]

lemma subD1 (M M' : MedG p σ) : (TowG.sub M.T M'.T).D 1 = fun x => M'.q1 x - M.q1 x := by
  funext x
  show M'.T.D 1 x - M.T.D 1 x = _
  rw [M'.e1, M.e1]

end diff

end PaperVerify.IM2

#print axioms PaperVerify.IM2.MedG.InZG.toInZ
#print axioms PaperVerify.IM2.diffNG_le_MbG
