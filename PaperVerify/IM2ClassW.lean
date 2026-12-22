import PaperVerify.IM2WeakB
import PaperVerify.IM2ClassI

/-! # integer `s ≥ 4` — the class `Z` for `s = p + 4` with a weak top derivative

A tower `D₀, …, D_{p+4}`: `D_j` continuous on `[0,1]` for `j ≤ p + 3`, `D_{j+1} = D_j'` on
`(0,1)` for `j ≤ p + 2`, `D_{p+4} ∈ L²` with `D_{p+3}(y) - D_{p+3}(x) = ∫_x^y D_{p+4}`;
`‖·‖²_{H^s} = Σ_{j ≤ p+4} ∫₀¹ D_j²`.  With the top derivative taken in this weak sense the class
is closed under the limits used for the existence of minimizers; `p = 0` is `s = 4`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma WDer.sub {u v g h : ℝ → ℝ} (hu : WDer u g 0 1) (hv : WDer v h 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hh : IntervalIntegrable h volume 0 1) :
    WDer (fun x => u x - v x) (fun x => g x - h x) 0 1 := fun x hx y hy hxy => by
  have sub : uIcc x y ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 hy.2
  show u y - v y - (u x - v x) = ∫ t in x..y, (g t - h t)
  rw [intervalIntegral.integral_sub (hg.mono_set sub) (hh.mono_set sub), ← hu x hx y hy hxy,
    ← hv x hx y hy hxy]
  ring

lemma WDer.lin {u v g h : ℝ → ℝ} (hu : WDer u g 0 1) (hv : WDer v h 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hh : IntervalIntegrable h volume 0 1) (a b : ℝ) :
    WDer (fun x => a * u x + b * v x) (fun x => a * g x + b * h x) 0 1 := fun x hx y hy hxy => by
  have sub : uIcc x y ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 hy.2
  show a * u y + b * v y - (a * u x + b * v x) = ∫ t in x..y, (a * g t + b * h t)
  rw [intervalIntegral.integral_add ((hg.mono_set sub).const_mul a) ((hh.mono_set sub).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← hu x hx y hy hxy, ← hv x hx y hy hxy]
  ring

/-- a tower of derivatives up to order `p + 4`, top level in `L²` as a weak derivative -/
structure TowW (p : ℕ) where
  D : ℕ → ℝ → ℝ
  dD : ∀ j, j < p + 3 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x
  wTop : WDer (D (p + 3)) (D (p + 4)) 0 1
  cD : ∀ j, j ≤ p + 3 → ContinuousOn (D j) (Icc 0 1)
  iTop : IntervalIntegrable (D (p + 4)) volume 0 1
  iTop2 : IntervalIntegrable (fun x => D (p + 4) x ^ 2) volume 0 1

namespace TowW

variable {p : ℕ}

lemma ii (T : TowW p) {j : ℕ} (hj : j ≤ p + 4) : IntervalIntegrable (T.D j) volume 0 1 := by
  rcases Nat.lt_or_ge j (p + 4) with h | h
  · exact (T.cD j (by omega)).intervalIntegrable_of_Icc zero_le_one
  · have e : j = p + 4 := by omega
    rw [e]; exact T.iTop

lemma ii2 (T : TowW p) {j : ℕ} (hj : j ≤ p + 4) :
    IntervalIntegrable (fun x => T.D j x ^ 2) volume 0 1 := by
  rcases Nat.lt_or_ge j (p + 4) with h | h
  · exact (psq (T.cD j (by omega))).intervalIntegrable_of_Icc zero_le_one
  · have e : j = p + 4 := by omega
    rw [e]; exact T.iTop2

/-- `‖·‖²_{H^s}` -/
noncomputable def nsq (T : TowW p) : ℝ :=
  ∑ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, T.D j x ^ 2

lemma nsq_nonneg (T : TowW p) : 0 ≤ T.nsq :=
  Finset.sum_nonneg fun j _ => int_sq_nonneg (T.D j)

lemma term_le (T : TowW p) {j : ℕ} (hj : j ≤ p + 4) : ∫ x in (0:ℝ)..1, T.D j x ^ 2 ≤ T.nsq :=
  Finset.single_le_sum (f := fun j => ∫ x in (0:ℝ)..1, T.D j x ^ 2)
    (s := Finset.range (p + 5)) (a := j) (fun i _ => int_sq_nonneg (T.D i))
    (Finset.mem_range.2 (by omega))

lemma XB_le (T : TowW p) :
    (∫ x in (0:ℝ)..1, T.D 0 x ^ 2) + (∫ x in (0:ℝ)..1, T.D (p + 4) x ^ 2) ≤ T.nsq := by
  have h := Finset.single_le_sum (f := fun j => ∫ x in (0:ℝ)..1, T.D j x ^ 2)
    (s := Finset.range (p + 4)) (a := 0) (fun i _ => int_sq_nonneg (T.D i))
    (Finset.mem_range.2 (by omega))
  unfold nsq
  rw [Finset.sum_range_succ]
  linarith

/-- `T' - T` -/
noncomputable def sub (T T' : TowW p) : TowW p where
  D := fun j x => T'.D j x - T.D j x
  dD := fun j hj x hx => (T'.dD j hj x hx).sub (T.dD j hj x hx)
  cD := fun j hj => (T'.cD j hj).sub (T.cD j hj)
  wTop := WDer.sub T'.wTop T.wTop T'.iTop T.iTop
  iTop := T'.iTop.sub T.iTop
  iTop2 := ii_sq_sub T'.iTop T.iTop T'.iTop2 T.iTop2

lemma add_le (A B C : TowW p) (h : ∀ j x, C.D j x = A.D j x + B.D j x) :
    C.nsq ≤ 2 * A.nsq + 2 * B.nsq := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ p + 4 := by have := Finset.mem_range.1 hj; omega
  have e : ∫ x in (0:ℝ)..1, C.D j x ^ 2 = ∫ x in (0:ℝ)..1, (A.D j x + B.D j x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [h]
  rw [e]
  exact int_add_sq_leL (A.ii2 hj') (B.ii2 hj') (by simpa only [h] using C.ii2 hj')

lemma sub_le (A B C : TowW p) (h : ∀ j x, C.D j x = A.D j x - B.D j x) :
    C.nsq ≤ 2 * A.nsq + 2 * B.nsq := by
  unfold nsq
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

lemma nsq_le' (T T' : TowW p) : T'.nsq ≤ 2 * (sub T T').nsq + 2 * T.nsq :=
  add_le (sub T T') T T' fun j x => by
    show T'.D j x = (T'.D j x - T.D j x) + T.D j x
    ring

lemma sub_nsq_le (T T' : TowW p) : (sub T T').nsq ≤ 2 * T'.nsq + 2 * T.nsq :=
  sub_le T' T (sub T T') fun _ _ => rfl

/-- `|D_j| ≤ 2 ‖·‖_{H^s}` for `j < p + 4` -/
lemma sup_tow (T : TowW p) {j : ℕ} (hj : j < p + 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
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

end TowW

/-- the interpolation inequality on towers, `s = p + 4` -/
lemma interp_W (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : TowW p,
    ∫ x in (0:ℝ)..1, T.D 1 x ^ 2 ≤
      C * (∫ x in (0:ℝ)..1, T.D 0 x ^ 2) ^ (1 - 1 / ((p:ℝ) + 4)) *
        ((∫ x in (0:ℝ)..1, T.D 0 x ^ 2) + ∫ x in (0:ℝ)..1, T.D (p + 4) x ^ 2) ^
          (1 / ((p:ℝ) + 4)) := by
  obtain ⟨C, hC, H⟩ := interp_towerW (p + 2)
  refine ⟨C, hC, fun T => ?_⟩
  have h := H T.D (fun j hj => T.cD j (by omega)) (fun j hj => T.dD j (by omega)) T.wTop T.iTop T.iTop2
  have e : (((p + 2 : ℕ) : ℝ) + 2) = (p:ℝ) + 4 := by push_cast; ring
  rw [e] at h
  exact h

/-- a medium of the class `H^s`, `s = p + 4` -/
structure MedW (p : ℕ) extends Med where
  T : TowW p
  e0 : T.D 0 = q
  e1 : T.D 1 = q1
  e2 : T.D 2 = q2
  e3 : T.D 3 = q3

/-- the reference function is a tower -/
abbrev RefW (p : ℕ) := TowW p

/-- the radius for the `C³` class -/
noncomputable def QrW {p : ℕ} (r : RefW p) (R : ℝ) : ℝ :=
  2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)

/-- a bound for the `H^s` diameter of the class -/
noncomputable def MbW {p : ℕ} (r : RefW p) (R : ℝ) : ℝ :=
  Real.sqrt (4 * (2 * R ^ 2 + 2 * r.nsq))

namespace MedW

variable {p : ℕ} (M : MedW p)

/-- `‖q - q_ref‖²_{H^s}` -/
noncomputable def dist2 (r : RefW p) : ℝ := (TowW.sub r M.T).nsq

/-- `‖q‖²_{H^s}` -/
noncomputable def nsq : ℝ := M.T.nsq

/-- the class `Z` -/
structure InZW (μ : ℝ) (r : RefW p) (R : ℝ) : Prop where
  hμ : 0 < μ
  lb : ∀ x, μ ≤ 1 + M.q x
  dist : M.dist2 r ≤ R ^ 2

lemma nsq_le (r : RefW p) : M.nsq ≤ 2 * M.dist2 r + 2 * r.nsq := TowW.nsq_le' r M.T

theorem InZW.toInZ {μ R : ℝ} {r : RefW p} (h : M.InZW μ r R) : M.InZ μ (QrW r R) := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  have hb : ∀ {j : ℕ}, j < p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |M.T.D j x| ≤ QrW r R := fun hj x hx => by
    have := M.T.sup_tow hj hx
    unfold QrW
    show |M.T.D _ x| ≤ 2 * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)
    have e : M.T.nsq = M.nsq := rfl
    rw [e] at this
    linarith
  refine ⟨h.hμ, by unfold QrW; positivity, h.lb, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have := hb (j := 0) (by omega) x hx; rwa [M.e0] at this
  · have := hb (j := 1) (by omega) x hx; rwa [M.e1] at this
  · have := hb (j := 2) (by omega) x hx; rwa [M.e2] at this
  · have := hb (j := 3) (by omega) x hx; rwa [M.e3] at this

end MedW

section diff

variable {p : ℕ}

/-- `‖q̃ - q‖²_{H^s}` -/
noncomputable def diffNW (M M' : MedW p) : ℝ := (TowW.sub M.T M'.T).nsq

lemma diffNW_nonneg (M M' : MedW p) : 0 ≤ diffNW M M' := TowW.nsq_nonneg _

lemma diffNW_le (M M' : MedW p) : diffNW M M' ≤ 2 * M'.nsq + 2 * M.nsq :=
  TowW.sub_nsq_le M.T M'.T

lemma diffNI_le_MbW {μ R : ℝ} {r : RefW p} {M M' : MedW p} (hZ : M.InZW μ r R)
    (hZ' : M'.InZW μ r R) : diffNW M M' ≤ MbW r R ^ 2 := by
  have a := diffNW_le M M'
  have b := M.nsq_le r
  have b' := M'.nsq_le r
  have c := hZ.dist
  have c' := hZ'.dist
  rw [MbW, Real.sq_sqrt (by have := r.nsq_nonneg; positivity)]
  linarith

lemma subD0W (M M' : MedW p) : (TowW.sub M.T M'.T).D 0 = fun x => M'.q x - M.q x := by
  funext x
  show M'.T.D 0 x - M.T.D 0 x = _
  rw [M'.e0, M.e0]

lemma subD1W (M M' : MedW p) : (TowW.sub M.T M'.T).D 1 = fun x => M'.q1 x - M.q1 x := by
  funext x
  show M'.T.D 1 x - M.T.D 1 x = _
  rw [M'.e1, M.e1]

end diff

end PaperVerify.IM2

#print axioms PaperVerify.IM2.MedW.InZW.toInZ
#print axioms PaperVerify.IM2.interp_W
