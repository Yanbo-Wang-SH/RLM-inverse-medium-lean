import PaperVerify.IM2Lsc
import PaperVerify.IM2Holder

/-! # compactness of the class `Z` (`s = 3 + σ`), part A

A sequence in `Z` has a subsequence along which `q, q', q'', q'''` converge uniformly on `[0,1]`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

/-- `x ↦ max 0 (min x 1)` -/
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 1)

lemma clamp_mem (x : ℝ) : clamp x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clamp x = x := by
  unfold clamp; rw [min_eq_left hx.2, max_eq_right hx.1]

lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)

lemma sup4 {σ μ R : ℝ} (hσ : 1/2 < σ) {r : RefS σ} {M : MedHs σ} (h : M.InZHs μ r R) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    |M.q x| ≤ QrS r R ∧ |M.q1 x| ≤ QrS r R ∧ |M.q2 x| ≤ QrS r R ∧ |M.q3 x| ≤ QrS r R := by
  have hn : Real.sqrt M.nsq ≤ Real.sqrt (2 * R ^ 2 + 2 * r.nsq) := by
    apply Real.sqrt_le_sqrt
    have := M.nsq_le r
    have := h.dist
    linarith
  have hC := MedHs.Cσ_nonneg hσ
  have hk : (2 + MedHs.Cσ σ) * Real.sqrt M.nsq ≤ QrS r R :=
    mul_le_mul_of_nonneg_left hn (by linarith)
  obtain ⟨a, b, c, d⟩ := M.sup_bounds hσ hx
  exact ⟨a.trans hk, b.trans hk, c.trans hk, d.trans hk⟩

lemma sem_q3_le {σ μ R : ℝ} {r : RefS σ} {M : MedHs σ} (h : M.InZHs μ r R) :
    (Sem σ M.q3 0 1).toReal ≤ 2 * R ^ 2 + 2 * r.nsq := by
  have h1 := M.nsq_le r
  have h2 := h.dist
  have h3 : (Sem σ M.q3 0 1).toReal ≤ M.nsq := by
    unfold MedHs.nsq Hsq
    linarith [int_sq_nonneg M.q, int_sq_nonneg M.q1, int_sq_nonneg M.q2, int_sq_nonneg M.q3]
  linarith

theorem limit_fun {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefS σ) (M : ℕ → MedHs σ)
    (hZ : ∀ n, (M n).InZHs μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F0 F1 F2 F3 : ℝ → ℝ,
      (Continuous F0 ∧ Continuous F1 ∧ Continuous F2 ∧ Continuous F3) ∧
      (∀ x, x ≤ 0 → F1 x = F1 0) ∧ (∀ x, 1 ≤ x → F1 x = F1 1) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
        |(M (φ n)).q x - F0 x| ≤ ε ∧ |(M (φ n)).q1 x - F1 x| ≤ ε ∧
          |(M (φ n)).q2 x - F2 x| ≤ ε ∧ |(M (φ n)).q3 x - F3 x| ≤ ε := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrS r R := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 2 * R ^ 2 + 2 * r.nsq := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; exact (abs_nonneg _).trans (sup4 hσ (hZ 0) (left_mem_Icc.2 zero_le_one)).1
  have hCσ := MedHs.Cσ_nonneg hσ
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = 2 * (MedHs.Cσ σ * Real.sqrt N2) := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
  have hα : 0 < σ - 1/2 := by linarith
  have key := unif_subseq4 (f0 := fun n => (M n).q) (f1 := fun n => (M n).q1)
    (f2 := fun n x => (M n).q2 (clamp x)) (f3 := fun n => (M n).q3) (Cb := Q) (C := Q + C3) hα
    (fun n => ⟨(M n).qc, (M n).hc1,
      (M n).hc2.comp_continuous continuous_clamp clamp_mem, (M n).c3⟩)
    (fun n x hx => by
      obtain ⟨a, b, c, d⟩ := sup4 hσ (hZ n) hx
      rw [← hQ] at a b c d
      refine ⟨a, b, ?_, d⟩
      show |(M n).q2 (clamp x)| ≤ Q
      rw [clamp_of_mem hx]; exact c)
    (fun n x hx y hy => by
      have := lip_of_deriv (M n).qc.continuousOn (fun t _ => (M n).hd t)
        (M n).hc1.continuousOn (C := Q)
        (fun t ht => by rw [hQ]; exact (sup4 hσ (hZ n) ht).2.1) x hx y hy
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (abs_nonneg _) _)))
    (fun n x hx y hy => by
      have := lip_of_deriv (M n).hc1.continuousOn (M n).hd2 (M n).hc2 (C := Q)
        (fun t ht => by rw [hQ]; exact (sup4 hσ (hZ n) ht).2.2.1) x hx y hy
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (abs_nonneg _) _)))
    (fun n x hx y hy => by
      show |(M n).q2 (clamp x) - (M n).q2 (clamp y)| ≤ _
      rw [clamp_of_mem hx, clamp_of_mem hy]
      have := lip_of_deriv (M n).hc2 (M n).hd3 (M n).hc3 (C := Q)
        (fun t ht => by rw [hQ]; exact (sup4 hσ (hZ n) ht).2.2.2) x hx y hy
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (abs_nonneg _) _)))
    (fun n x hx y hy => by
      have hS : Real.sqrt (Sem σ (M n).q3 0 1).toReal ≤ Real.sqrt N2 := by
        rw [hN2]; exact Real.sqrt_le_sqrt (sem_q3_le (hZ n))
      have main : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < b →
          |(M n).q3 a - (M n).q3 b| ≤ (Q + C3) * |a - b| ^ (σ - 1/2) := by
        intro a ha b hb hab
        have h := holder_frac hσ (M n).c3.continuousOn (M n).fin ha hb hab
        rw [abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)]
        have hp : 0 ≤ (b - a) ^ (σ - 1/2) := Real.rpow_nonneg (sub_pos.2 hab).le _
        have e : MedHs.Cσ σ = Real.sqrt 2 / (1 - (1/2:ℝ) ^ (σ - 1/2)) := rfl
        rw [← e] at h
        calc |(M n).q3 a - (M n).q3 b|
            ≤ 2 * (MedHs.Cσ σ * ((b - a) ^ (σ - 1/2) *
                Real.sqrt (Sem σ (M n).q3 0 1).toReal)) := h
          _ ≤ 2 * (MedHs.Cσ σ * ((b - a) ^ (σ - 1/2) * Real.sqrt N2)) := by
              have := mul_le_mul_of_nonneg_left hS hp
              have := mul_le_mul_of_nonneg_left this hCσ
              linarith
          _ = C3 * (b - a) ^ (σ - 1/2) := by rw [hC3]; ring
          _ ≤ (Q + C3) * (b - a) ^ (σ - 1/2) :=
              mul_le_mul_of_nonneg_right (by linarith) hp
      rcases lt_trichotomy x y with h | h | h
      · exact main x hx y hy h
      · rw [h, sub_self, abs_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [abs_sub_comm, abs_sub_comm x y]; exact main y hy x hx h)
  obtain ⟨φ, hφ, F0, F1, F2, F3, hc, e1, e1', hl⟩ := key
  refine ⟨φ, hφ, F0, F1, F2, F3, hc, e1, e1', fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  obtain ⟨a, b, c, d⟩ := hN n hn x hx
  refine ⟨a, b, ?_, d⟩
  have : (M (φ n)).q2 (clamp x) = (M (φ n)).q2 x := by rw [clamp_of_mem hx]
  rw [← this]; exact c

end PaperVerify.IM2

#print axioms PaperVerify.IM2.limit_fun
