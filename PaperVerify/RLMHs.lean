import PaperVerify.RLMH4
import PaperVerify.InterpFracSub

/-! # The paper with the `H^s` class, `s = 3 + σ ∈ (7/2, 4)`

The class `Z` of the paper for non-integer `s = 3 + σ`, `σ ∈ (1/2, 1)`, with the
Sobolev–Slobodeckij norm
`‖f‖²_{H^s} = Σ_{j≤3} ‖f^{(j)}‖²_{L²(0,1)} + [f⁽³⁾]²_σ`,
`[g]²_σ = ∫₀¹∫₀¹ |g(x)-g(y)|²/|x-y|^{1+2σ}`:
`q ∈ C³[0,1]` with `[q⁽³⁾]_σ < ∞`, `q = q' = 0` at the endpoints, `1 + q ≥ μ₀`,
`‖q - q_ref‖_{H^s} ≤ R_Z`.

* `MedHs.toInZ`: `H^s ↪ C³` (via `InterpFrac.sup_frac`, which needs `σ > 1/2`, i.e. `s > 7/2`);
* `thm_ls_Hs`, `thm_rem_Hs`: thm:ls (form (A1), defect `β‖h‖_{H^s}`) and thm:rem;
* `cor_rem_Hs`: cor:rem with the paper's exponent `κ = 2 - 1/s`, via the fractional
  Gagliardo–Nirenberg inequality `InterpFrac.interp_frac`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real ENNReal

namespace PaperVerify.RLM

open PaperVerify.InterpFrac (Sem)

/-- a medium in `H^s`, `s = 3 + σ` (`q⁽³⁾` extended continuously to `ℝ`) -/
structure MedHs (σ : ℝ) extends Med where
  c3 : Continuous q3
  fin : Sem σ q3 0 1 ≠ ⊤

/-- the reference function `q_ref ∈ H^s` -/
structure RefS (σ : ℝ) where
  r0 : ℝ → ℝ
  r1 : ℝ → ℝ
  r2 : ℝ → ℝ
  r3 : ℝ → ℝ
  d0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r0 (r1 x) x
  d1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r1 (r2 x) x
  d2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r2 (r3 x) x
  c0 : ContinuousOn r0 (Icc 0 1)
  c1 : ContinuousOn r1 (Icc 0 1)
  c2 : ContinuousOn r2 (Icc 0 1)
  c3 : Continuous r3
  fin : Sem σ r3 0 1 ≠ ⊤

/-- `‖(f₀,…,f₃)‖²_{H^s} = Σ ∫₀¹ f_j² + [f₃]²_σ` -/
noncomputable def Hsq (σ : ℝ) (f0 f1 f2 f3 : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, f0 x ^ 2) + (∫ x in (0:ℝ)..1, f1 x ^ 2) + (∫ x in (0:ℝ)..1, f2 x ^ 2) +
    (∫ x in (0:ℝ)..1, f3 x ^ 2) + (Sem σ f3 0 1).toReal

namespace RefS
variable {σ : ℝ} (r : RefS σ)
noncomputable def nsq : ℝ := Hsq σ r.r0 r.r1 r.r2 r.r3
lemma nsq_nonneg : 0 ≤ r.nsq := by
  unfold nsq Hsq
  linarith [int_sq_nonneg r.r0, int_sq_nonneg r.r1, int_sq_nonneg r.r2, int_sq_nonneg r.r3,
    (ENNReal.toReal_nonneg : 0 ≤ (Sem σ r.r3 0 1).toReal)]
end RefS

namespace MedHs

variable {σ : ℝ} (M : MedHs σ)

/-- `‖q - q_ref‖²_{H^s}` -/
noncomputable def dist2 (r : RefS σ) : ℝ :=
  Hsq σ (fun x => M.q x - r.r0 x) (fun x => M.q1 x - r.r1 x) (fun x => M.q2 x - r.r2 x)
    (fun x => M.q3 x - r.r3 x)

/-- `‖q‖²_{H^s}` -/
noncomputable def nsq : ℝ := Hsq σ M.q M.q1 M.q2 M.q3

/-- the class `Z` with `s = 3 + σ` -/
structure InZHs (μ : ℝ) (r : RefS σ) (R : ℝ) : Prop where
  hμ : 0 < μ
  lb : ∀ x, μ ≤ 1 + M.q x
  dist : M.dist2 r ≤ R ^ 2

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

end MedHs

/-! ### the seminorm of sums -/

lemma Sem_neg (σ : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Sem σ (fun x => -g x) a b = Sem σ g a b := by
  unfold Sem
  have : ∀ x y, (-g x - -g y) ^ 2 = (g x - g y) ^ 2 := fun x y => by ring
  simp only [this]

lemma Sem_add_le (σ : ℝ) {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (a b : ℝ) :
    Sem σ (fun x => g x + h x) a b ≤ 2 * Sem σ g a b + 2 * Sem σ h a b := by
  have := PaperVerify.InterpFrac.Sem_sub_le σ (h := fun x => -h x) hg hh.neg a b
  simp only [sub_neg_eq_add] at this
  rwa [Sem_neg] at this

/-- `[f + g]² ≤ 2[f]² + 2[g]²` for the real parts, finite case -/
lemma Sem_toReal_le {σ : ℝ} {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (fg : Sem σ g 0 1 ≠ ⊤) (fh : Sem σ h 0 1 ≠ ⊤) {F : ℝ → ℝ} (hF : ∀ x, F x = g x + h x) :
    Sem σ F 0 1 ≠ ⊤ ∧ (Sem σ F 0 1).toReal ≤ 2 * (Sem σ g 0 1).toReal + 2 * (Sem σ h 0 1).toReal := by
  have eF : F = fun x => g x + h x := funext hF
  subst eF
  have h1 := Sem_add_le σ hg hh 0 1
  have hfin : 2 * Sem σ g 0 1 + 2 * Sem σ h 0 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) fg, ENNReal.mul_ne_top (by norm_num) fh⟩
  refine ⟨ne_top_of_le_ne_top hfin h1, ?_⟩
  have := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) fg) (ENNReal.mul_ne_top (by norm_num) fh),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

namespace MedHs

variable {σ : ℝ} (M : MedHs σ)

lemma nsq_nonneg : 0 ≤ M.nsq := by
  unfold nsq Hsq
  linarith [int_sq_nonneg M.q, int_sq_nonneg M.q1, int_sq_nonneg M.q2, int_sq_nonneg M.q3,
    (ENNReal.toReal_nonneg : 0 ≤ (Sem σ M.q3 0 1).toReal)]

/-- the embedding constant `C_σ = √2 / (1 - 2^{-(σ-1/2)})` -/
noncomputable def Cσ (σ : ℝ) : ℝ := Real.sqrt 2 / (1 - (1/2:ℝ) ^ (σ - 1/2))

lemma Cσ_nonneg {σ : ℝ} (hσ : 1/2 < σ) : 0 ≤ Cσ σ := by
  unfold Cσ
  have : (1/2:ℝ) ^ (σ - 1/2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  exact div_nonneg (Real.sqrt_nonneg _) (by linarith)

/-- `|q^{(j)}| ≤ (2 + C_σ)‖q‖_{H^s}` on `[0,1]`, `j ≤ 3` (Sobolev embedding `H^s ↪ C³`, `s > 7/2`). -/
lemma sup_bounds (hσ : 1/2 < σ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |M.q x| ≤ (2 + Cσ σ) * Real.sqrt M.nsq ∧ |M.q1 x| ≤ (2 + Cσ σ) * Real.sqrt M.nsq ∧
    |M.q2 x| ≤ (2 + Cσ σ) * Real.sqrt M.nsq ∧ |M.q3 x| ≤ (2 + Cσ σ) * Real.sqrt M.nsq := by
  obtain ⟨c0, c1, c2, c3⟩ := M.cont
  obtain ⟨i0, i1, i2, i3⟩ := M.ii
  obtain ⟨j0, j1, j2, j3⟩ := M.ii2
  have hC := Cσ_nonneg hσ
  have hn := Real.sqrt_nonneg M.nsq
  have le : ∀ (t : ℝ), t ≤ M.nsq → Real.sqrt t ≤ Real.sqrt M.nsq := fun t h => Real.sqrt_le_sqrt h
  have n0 := int_sq_nonneg M.q
  have n1 := int_sq_nonneg M.q1
  have n2 := int_sq_nonneg M.q2
  have n3 := int_sq_nonneg M.q3
  have n4 : 0 ≤ (Sem σ M.q3 0 1).toReal := ENNReal.toReal_nonneg
  have e0 := le _ (show ∫ x in (0:ℝ)..1, M.q x ^ 2 ≤ M.nsq by unfold nsq Hsq; linarith)
  have e1 := le _ (show ∫ x in (0:ℝ)..1, M.q1 x ^ 2 ≤ M.nsq by unfold nsq Hsq; linarith)
  have e2 := le _ (show ∫ x in (0:ℝ)..1, M.q2 x ^ 2 ≤ M.nsq by unfold nsq Hsq; linarith)
  have e3 := le _ (show ∫ x in (0:ℝ)..1, M.q3 x ^ 2 ≤ M.nsq by unfold nsq Hsq; linarith)
  have e4 := le _ (show (Sem σ M.q3 0 1).toReal ≤ M.nsq by unfold nsq Hsq; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sup_le c0 (fun x _ => M.hd x) i1 j1 hx; nlinarith
  · have := sup_le c1 M.hd2 i2 j2 hx; nlinarith
  · have := sup_le c2 M.hd3 i3 j3 hx; nlinarith
  · have := PaperVerify.InterpFrac.sup_frac hσ c3 M.fin hx
    have := mul_le_mul_of_nonneg_left e4 hC
    unfold Cσ at *
    nlinarith

/-- `‖q‖²_{H^s} ≤ 2‖q - q_ref‖²_{H^s} + 2‖q_ref‖²_{H^s}` -/
lemma nsq_le (r : RefS σ) : M.nsq ≤ 2 * M.dist2 r + 2 * r.nsq := by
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
  have a3 := int_sq_le j3 (ii_sq_sub i3 (rc r.c3.continuousOn) j3 (rc2 r.c3.continuousOn))
    (rc2 r.c3.continuousOn)
  have a4 := (Sem_toReal_le (g := fun x => M.q3 x - r.r3 x) (M.c3.sub r.c3) r.c3
    (Sem_toReal_le (h := fun x => -r.r3 x) M.c3 r.c3.neg M.fin (by rw [Sem_neg]; exact r.fin)
      (F := fun x => M.q3 x - r.r3 x) (fun x => by ring)).1 r.fin (F := M.q3) (fun x => by ring)).2
  unfold nsq dist2 RefS.nsq Hsq
  linarith

/-- **`H^s ↪ C³`**: the `H^s` class lies in the `C³` class `InZ(μ, Q)`,
`Q = (2 + C_σ)√(2R² + 2‖q_ref‖²_{H^s})`. -/
theorem InZHs.toInZ (hσ : 1/2 < σ) {μ R : ℝ} {r : RefS σ} (h : M.InZHs μ r R) :
    M.InZ μ ((2 + Cσ σ) * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)) := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  have hC := Cσ_nonneg hσ
  have hk : (2 + Cσ σ) * Real.sqrt M.nsq ≤ (2 + Cσ σ) * Real.sqrt (2 * R ^ 2 + 2 * r.nsq) :=
    mul_le_mul_of_nonneg_left hn (by linarith)
  refine ⟨h.hμ, by positivity, h.lb, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · linarith [(M.sup_bounds hσ hx).1]
  · linarith [(M.sup_bounds hσ hx).2.1]
  · linarith [(M.sup_bounds hσ hx).2.2.1]
  · linarith [(M.sup_bounds hσ hx).2.2.2]

end MedHs

/-! ### the difference of two media -/

/-- `h = q̃ - q` as `C³` data -/
noncomputable def diffD3 {σ : ℝ} (M M' : MedHs σ) : PaperVerify.InterpFrac.D3 where
  h0 := fun x => M'.q x - M.q x
  h1 := fun x => M'.q1 x - M.q1 x
  h2 := fun x => M'.q2 x - M.q2 x
  h3 := fun x => M'.q3 x - M.q3 x
  d0 := fun x _ => (M'.hd x).sub (M.hd x)
  d1 := fun x hx => (M'.hd2 x hx).sub (M.hd2 x hx)
  d2 := fun x hx => (M'.hd3 x hx).sub (M.hd3 x hx)
  c0 := M'.cont.1.sub M.cont.1
  c1 := M'.cont.2.1.sub M.cont.2.1
  c2 := M'.cont.2.2.1.sub M.cont.2.2.1
  c3 := M'.cont.2.2.2.sub M.cont.2.2.2

/-- `‖q̃ - q‖²_{H^s}` -/
noncomputable def diffN {σ : ℝ} (M M' : MedHs σ) : ℝ :=
  Hsq σ (diffD3 M M').h0 (diffD3 M M').h1 (diffD3 M M').h2 (diffD3 M M').h3

lemma diff_fin {σ : ℝ} (M M' : MedHs σ) :
    Sem σ (diffD3 M M').h3 0 1 ≠ ⊤ ∧
      (Sem σ (diffD3 M M').h3 0 1).toReal ≤ 2 * (Sem σ M'.q3 0 1).toReal + 2 * (Sem σ M.q3 0 1).toReal := by
  have h := Sem_toReal_le (h := fun x => -M.q3 x) M'.c3 M.c3.neg M'.fin
    (by rw [Sem_neg]; exact M.fin)
    (F := (diffD3 M M').h3) (fun x => by simp only [diffD3]; ring)
  rwa [Sem_neg] at h

lemma diffN_le {σ : ℝ} (M M' : MedHs σ) : diffN M M' ≤ 2 * M'.nsq + 2 * M.nsq := by
  obtain ⟨i0, i1, i2, i3⟩ := M.ii
  obtain ⟨j0, j1, j2, j3⟩ := M.ii2
  obtain ⟨i0', i1', i2', i3'⟩ := M'.ii
  obtain ⟨j0', j1', j2', j3'⟩ := M'.ii2
  have a0 := int_sub_sq_le (ii_sq_sub i0' i0 j0' j0) j0' j0
  have a1 := int_sub_sq_le (ii_sq_sub i1' i1 j1' j1) j1' j1
  have a2 := int_sub_sq_le (ii_sq_sub i2' i2 j2' j2) j2' j2
  have a3 := int_sub_sq_le (ii_sq_sub i3' i3 j3' j3) j3' j3
  have a4 := (diff_fin M M').2
  unfold diffN MedHs.nsq Hsq
  simp only [diffD3] at a4 ⊢
  linarith

/-- the `C³` constant of the class -/
noncomputable def QrS {σ : ℝ} (r : RefS σ) (R : ℝ) : ℝ :=
  (2 + MedHs.Cσ σ) * Real.sqrt (2 * R ^ 2 + 2 * r.nsq)

/-! ### thm:ls, thm:rem, cor:rem for the `H^s` class -/

/-- **thm:rem** for the `H^s` class, `s = 3 + σ ∈ (7/2, 4)`. -/
theorem thm_rem_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) {r : RefS σ} (M M' : MedHs σ)
    (hZ : M.InZHs μ r R) (hZ' : M'.InZHs μ r R) (K : ℝ) :
    ∫ k in Ioc 0 K, omg k * ‖Rem M.toMed M'.toMed k‖ ^ 2 ≤ cRem μ (QrS r R) *
      (((∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) + ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2) *
        ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) :=
  (thm_rem M.toMed M'.toMed (MedHs.InZHs.toInZ M hσ hZ) (MedHs.InZHs.toInZ M' hσ hZ') K).2

/-- **cor:rem** for the `H^s` class with the paper's exponent `κ = 2 - 1/s`, `s = 3 + σ`:
`‖R‖²_{Y} ≤ A ‖h‖^{2κ}_{L²}`. -/
theorem cor_rem_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M M' : MedHs σ, M.InZHs μ r R → M'.InZHs μ r R → ∀ K : ℝ,
      ∫ k in Ioc 0 K, omg k * ‖Rem M.toMed M'.toMed k‖ ^ 2 ≤
        A * (∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) ^ (2 - 1 / (3 + σ)) := by
  set Q := QrS r R
  set θ : ℝ := 1 / (3 + σ)
  set Nb := 4 * (2 * R ^ 2 + 2 * r.nsq)
  have hσ0 : 0 ≤ σ := by linarith
  have hθ0 : 0 < θ := by positivity
  have hQ : 0 ≤ Q := by
    have := MedHs.Cσ_nonneg hσ
    unfold Q QrS; positivity
  have hNb : 0 ≤ Nb := by have := r.nsq_nonneg; positivity
  refine ⟨max 0 (cRem μ Q * (4003 * Nb ^ θ)), le_max_left _ _, fun M M' hZ hZ' K => ?_⟩
  have hC : 0 ≤ cRem μ Q := by
    have hZ1 : M.InZ μ Q := MedHs.InZHs.toInZ M hσ hZ
    have hZ1' : M'.InZ μ Q := MedHs.InZHs.toInZ M' hσ hZ'
    obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hNn⟩ := consts_nonneg hZ1 hZ1'
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hc0 : 0 < c0 μ Q := lt_min hμ (by positivity)
    unfold cRem cLow cSmall cLarge; positivity
  have hmain := thm_rem_Hs hσ M M' hZ hZ' K
  set D := diffD3 M M'
  have hI := PaperVerify.InterpFrac.interp_frac D hσ0 (diff_fin M M').1
  have e0 : ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2 = ∫ x in (0:ℝ)..1, D.h0 x ^ 2 :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have e1 : ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2 = ∫ x in (0:ℝ)..1, D.h1 x ^ 2 :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  rw [e0, e1] at hmain; rw [e0]
  set L2 := ∫ x in (0:ℝ)..1, D.h0 x ^ 2
  set D2 := ∫ x in (0:ℝ)..1, D.h1 x ^ 2
  set B := (Sem σ D.h3 0 1).toReal
  have hL0 : 0 ≤ L2 := int_sq_nonneg _
  have hD0 : 0 ≤ D2 := int_sq_nonneg _
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hLB : L2 + B ≤ Nb := by
    have a := diffN_le M M'
    have b := M.nsq_le r
    have b' := M'.nsq_le r
    have c := hZ.dist
    have c' := hZ'.dist
    have : L2 + B ≤ diffN M M' := by
      unfold diffN Hsq
      linarith [int_sq_nonneg D.h1, int_sq_nonneg D.h2, int_sq_nonneg D.h3]
    simp only [Nb]; linarith
  have hLθ : L2 ^ θ ≤ Nb ^ θ := Real.rpow_le_rpow hL0 (by linarith) hθ0.le
  have hD : D2 ≤ 4002 * Nb ^ θ * L2 ^ (1 - θ) := by
    calc D2 ≤ 4002 * L2 ^ (1 - θ) * (L2 + B) ^ θ := hI
      _ ≤ 4002 * L2 ^ (1 - θ) * Nb ^ θ := by
          gcongr
      _ = _ := by ring
  have hL : L2 ≤ Nb ^ θ * L2 ^ (1 - θ) := by
    calc L2 = L2 ^ θ * L2 ^ (1 - θ) := by
          rw [← Real.rpow_add' hL0 (by norm_num)]; norm_num
      _ ≤ Nb ^ θ * L2 ^ (1 - θ) := by gcongr
  have hpow : L2 ^ (1 - θ) * L2 = L2 ^ (2 - θ) := by
    have hθ1 : θ < 1 := by simp only [θ]; rw [div_lt_one (by linarith)]; linarith
    rw [← Real.rpow_add_one' hL0 (by intro h; linarith)]; ring_nf
  refine hmain.trans ?_
  calc cRem μ Q * ((L2 + D2) * L2)
      ≤ cRem μ Q * ((4003 * Nb ^ θ * L2 ^ (1 - θ)) * L2) := by
        gcongr; linarith
    _ = cRem μ Q * (4003 * Nb ^ θ) * (L2 ^ (1 - θ) * L2) := by ring
    _ = cRem μ Q * (4003 * Nb ^ θ) * L2 ^ (2 - θ) := by rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0 _)

/-- the perturbation `h = q₂ - q₁` -/
noncomputable def diffPertS {σ : ℝ} (M1 M2 : MedHs σ) : Pert where
  h := fun x => M2.q x - M1.q x
  h1 := fun x => M2.q1 x - M1.q1 x
  h2 := fun x => M2.q2 x - M1.q2 x
  hd := fun x => (M2.hd x).sub (M1.hd x)
  hc1 := M2.hc1.sub M1.hc1
  h0 := fun t ht => by simp [M1.h0 t ht, M2.h0 t ht]
  hd2 := fun x hx => (M2.hd2 x hx).sub (M1.hd2 x hx)
  hc2 := M2.hc2.sub M1.hc2

/-- `|h|, |h'|, |h''| ≤ 2‖h‖_{H^s}` on `[0,1]` -/
lemma diff_supS {σ : ℝ} (M1 M2 : MedHs σ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(diffPertS M1 M2).h x| ≤ 2 * Real.sqrt (diffN M1 M2) ∧
    |(diffPertS M1 M2).h1 x| ≤ 2 * Real.sqrt (diffN M1 M2) ∧
    |(diffPertS M1 M2).h2 x| ≤ 2 * Real.sqrt (diffN M1 M2) := by
  set D := diffD3 M1 M2
  have le : ∀ (t : ℝ), t ≤ diffN M1 M2 → Real.sqrt t ≤ Real.sqrt (diffN M1 M2) :=
    fun t h => Real.sqrt_le_sqrt h
  have n0 := int_sq_nonneg D.h0
  have n1 := int_sq_nonneg D.h1
  have n2 := int_sq_nonneg D.h2
  have n3 := int_sq_nonneg D.h3
  have n4 : 0 ≤ (Sem σ D.h3 0 1).toReal := ENNReal.toReal_nonneg
  have e0 := le _ (show ∫ x in (0:ℝ)..1, D.h0 x ^ 2 ≤ diffN M1 M2 by unfold diffN Hsq; linarith)
  have e1 := le _ (show ∫ x in (0:ℝ)..1, D.h1 x ^ 2 ≤ diffN M1 M2 by unfold diffN Hsq; linarith)
  have e2 := le _ (show ∫ x in (0:ℝ)..1, D.h2 x ^ 2 ≤ diffN M1 M2 by unfold diffN Hsq; linarith)
  have e3 := le _ (show ∫ x in (0:ℝ)..1, D.h3 x ^ 2 ≤ diffN M1 M2 by unfold diffN Hsq; linarith)
  have ci : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 :=
    fun h => h.intervalIntegrable_of_Icc zero_le_one
  have ci2 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) →
      IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    fun h => (h.pow 2).intervalIntegrable_of_Icc zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · have := sup_le D.c0 D.d0 (ci D.c1) (ci2 D.c1) hx
    change |D.h0 x| ≤ _; linarith
  · have := sup_le D.c1 D.d1 (ci D.c2) (ci2 D.c2) hx
    change |D.h1 x| ≤ _; linarith
  · have := sup_le D.c2 D.d2 (ci D.c3) (ci2 D.c3) hx
    change |D.h2 x| ≤ _; linarith

/-- **thm:ls** for the `H^s` class, `s = 3 + σ ∈ (7/2, 4)`, in the form (A1) of the paper:
`‖h‖_{L²} ≤ C_s ‖DF(q)h‖_{Y} + C k^{-3/2} ‖h‖_{H^s}`. -/
theorem thm_ls_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs C : ℝ, 0 ≤ Cs ∧ 0 ≤ C ∧ ∀ M M1 M2 : MedHs σ, M.InZHs μ r R → M1.InZHs μ r R →
      M2.InZHs μ r R → ∀ kn : ℝ, 1 ≤ kn →
      Real.sqrt (∫ x in (0:ℝ)..1, (M2.q x - M1.q x) ^ 2) ≤
        Cs * Real.sqrt (∫ k in (1:ℝ)..kn, ‖DF M.q (fun x => M2.q x - M1.q x) k‖ ^ 2 / k ^ 2) +
          C * kn ^ (-(3:ℝ) / 2) * Real.sqrt (diffN M1 M2) := by
  have hQ : 0 ≤ QrS r R := by
    have := MedHs.Cσ_nonneg hσ
    have := r.nsq_nonneg
    unfold QrS; positivity
  obtain ⟨Cs, C, hCs, hC, H⟩ := Med.thm_ls_unif hμ hQ
  refine ⟨Cs, 2 * C, hCs, by positivity, fun M M1 M2 hZ _ _ kn hkn => ?_⟩
  have hZ1 : M.InZ μ (QrS r R) := MedHs.InZHs.toInZ M hσ hZ
  have := H M.toMed hZ1 (diffPertS M1 M2) (2 * Real.sqrt (diffN M1 M2))
    (fun x hx => diff_supS M1 M2 hx) kn hkn
  calc _ ≤ _ := this
    _ = _ := by simp only [diffPertS]; ring

end PaperVerify.RLM
