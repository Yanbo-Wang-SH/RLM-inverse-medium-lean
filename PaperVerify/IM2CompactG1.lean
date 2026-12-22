import PaperVerify.IM2Minimizer
import PaperVerify.IM2ClassG

/-! # compactness of the class `Z` for `s = p + 4 + σ`, `1/2 < σ`, part 1

A common uniformly convergent subsequence for all tower levels `D_0, …, D_{p+4}`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

/-- a common uniformly convergent subsequence for finitely many sequences -/
theorem unif_subseq_fam {f : ℕ → ℕ → ℝ → ℝ} {Cb C : ℝ} {a : ℕ → ℝ} (m : ℕ)
    (ha : ∀ j < m, 0 < a j) (hc : ∀ j < m, ∀ n, Continuous (f j n))
    (hb : ∀ j < m, ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |f j n x| ≤ Cb)
    (hh : ∀ j < m, ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |f j n x - f j n y| ≤ C * |x - y| ^ a j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℕ → ℝ → ℝ,
      (∀ j < m, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
        (∀ x, 1 ≤ x → F j x = F j 1)) ∧
      ∀ j < m, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |f j (φ n) x - F j x| ≤ ε := by
  induction m with
  | zero =>
    exact ⟨id, strictMono_id, fun _ _ => 0, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    obtain ⟨φ, hφ, F, hF, hl⟩ := ih (fun j hj => ha j (by omega)) (fun j hj => hc j (by omega))
      (fun j hj => hb j (by omega)) (fun j hj => hh j (by omega))
    obtain ⟨ψ, hψ, G, cG, eG, eG', lG⟩ := unif_subseq (f := fun n => f m (φ n))
      (ha m (by omega)) (fun n => hc m (by omega) _) (fun n => hb m (by omega) _)
      (fun n => hh m (by omega) _)
    obtain ⟨F', hF'⟩ : ∃ F' : ℕ → ℝ → ℝ, F' = fun i => if i = m then G else F i := ⟨_, rfl⟩
    have em : F' m = G := by rw [hF']; exact if_pos rfl
    have en : ∀ j, j ≠ m → F' j = F j := fun j h => by rw [hF']; exact if_neg h
    refine ⟨fun n => φ (ψ n), fun x y hxy => hφ (hψ hxy), F', fun j hj => ?_,
      fun j hj ε hε => ?_⟩
    · by_cases h : j = m
      · rw [h, em]; exact ⟨cG, eG, eG'⟩
      · rw [en j h]; exact hF j (by omega)
    · by_cases h : j = m
      · rw [h, em]; exact lG ε hε
      · rw [en j h]
        obtain ⟨N, hN⟩ := hl j (by omega) ε hε
        exact ⟨N, fun n hn x hx => hN (ψ n) (le_trans hn (hψ.id_le n)) x hx⟩

/-- sup bound from an `L²` bound and an oscillation bound -/
lemma top_sup {g : ℝ → ℝ} {H : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hH : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |g x - g y| ≤ H) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    g x ^ 2 ≤ 2 * (∫ y in (0:ℝ)..1, g y ^ 2) + 2 * H ^ 2 := by
  have i0 : IntervalIntegrable (fun y => 2 * g y ^ 2) volume 0 1 :=
    (continuousOn_const.mul (psq hg)).intervalIntegrable_of_Icc zero_le_one
  have i1 : IntervalIntegrable (fun y => 2 * g y ^ 2 + 2 * H ^ 2) volume 0 1 :=
    ((continuousOn_const.mul (psq hg)).add continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have h := intervalIntegral.integral_mono_on zero_le_one (f := fun _ => g x ^ 2)
    (intervalIntegrable_const (μ := volume)) i1 (fun y hy => by
      have h1 := hH x hx y hy
      have h2 : (g x - g y) ^ 2 ≤ H ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      show g x ^ 2 ≤ 2 * g y ^ 2 + 2 * H ^ 2
      nlinarith [sq_nonneg (g x - 2 * g y)])
  have e : ∫ y in (0:ℝ)..1, (2 * g y ^ 2 + 2 * H ^ 2) =
      2 * (∫ y in (0:ℝ)..1, g y ^ 2) + 2 * H ^ 2 := by
    rw [intervalIntegral.integral_add i0 (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  rw [e] at h
  simpa using h

theorem limit_fun_G {p : ℕ} {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefG p σ) (M : ℕ → MedG p σ)
    (hZ : ∀ n, (M n).InZG μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℕ → ℝ → ℝ,
      (∀ j ≤ p + 4, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
        (∀ x, 1 ≤ x → F j x = F j 1)) ∧
      ∀ j ≤ p + 4, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
        |(M (φ n)).T.D j x - F j x| ≤ ε := by
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 2 * R ^ 2 + 2 * r.nsq := ⟨_, rfl⟩
  have hN20 : 0 ≤ N2 := by rw [hN2]; have := r.nsq_nonneg; positivity
  have hT : ∀ n, (M n).T.nsq ≤ N2 := fun n => by
    have h1 : (M n).T.nsq ≤ 2 * (M n).dist2 r + 2 * r.nsq := (M n).nsq_le r
    have := (hZ n).dist
    rw [hN2]; linarith
  have hCσ := MedHs.Cσ_nonneg hσ
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = 2 * (MedHs.Cσ σ * Real.sqrt N2) := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
  have hα : 0 < σ - 1/2 := by linarith
  have hol : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |(M n).T.D (p + 4) x - (M n).T.D (p + 4) y| ≤ C3 * |x - y| ^ (σ - 1/2) := by
    intro n x hx y hy
    have hS : Real.sqrt (Sem σ ((M n).T.D (p + 4)) 0 1).toReal ≤ Real.sqrt N2 :=
      Real.sqrt_le_sqrt (((M n).T.sem_le).trans (hT n))
    have main : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < b →
        |(M n).T.D (p + 4) a - (M n).T.D (p + 4) b| ≤ C3 * |a - b| ^ (σ - 1/2) := by
      intro a ha b hb hab
      have h := holder_frac hσ (M n).T.cTop.continuousOn (M n).T.fin ha hb hab
      rw [abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)]
      have hp : 0 ≤ (b - a) ^ (σ - 1/2) := Real.rpow_nonneg (sub_pos.2 hab).le _
      have e : MedHs.Cσ σ = Real.sqrt 2 / (1 - (1/2:ℝ) ^ (σ - 1/2)) := rfl
      rw [← e] at h
      calc |(M n).T.D (p + 4) a - (M n).T.D (p + 4) b|
          ≤ 2 * (MedHs.Cσ σ * ((b - a) ^ (σ - 1/2) *
              Real.sqrt (Sem σ ((M n).T.D (p + 4)) 0 1).toReal)) := h
        _ ≤ 2 * (MedHs.Cσ σ * ((b - a) ^ (σ - 1/2) * Real.sqrt N2)) := by
            have := mul_le_mul_of_nonneg_left hS hp
            have := mul_le_mul_of_nonneg_left this hCσ
            linarith
        _ = C3 * (b - a) ^ (σ - 1/2) := by rw [hC3]; ring
    rcases lt_trichotomy x y with h | h | h
    · exact main x hx y hy h
    · rw [h, sub_self, abs_zero]; exact mul_nonneg hC30 (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [abs_sub_comm, abs_sub_comm x y]; exact main y hy x hx h
  obtain ⟨Qt, hQt⟩ : ∃ Qt : ℝ, Qt = Real.sqrt (2 * N2 + 2 * C3 ^ 2) := ⟨_, rfl⟩
  have hQt0 : 0 ≤ Qt := by rw [hQt]; exact Real.sqrt_nonneg _
  have topb : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |(M n).T.D (p + 4) x| ≤ Qt := fun n x hx => by
    have h1 := top_sup (H := C3) (M n).T.cTop.continuousOn (fun a ha b hb => by
      refine (hol n a ha b hb).trans ?_
      have h1 : |a - b| ^ (σ - 1/2) ≤ 1 := Real.rpow_le_one (abs_nonneg _)
        (by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]) hα.le
      nlinarith) hx
    have h2 := ((M n).T.term_le (j := p + 4) le_rfl).trans (hT n)
    rw [hQt]; exact Real.abs_le_sqrt (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * Real.sqrt N2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have lowb : ∀ n, ∀ j < p + 4, ∀ x ∈ Icc (0:ℝ) 1, |(M n).T.D j x| ≤ Q := fun n j hj x hx => by
    have h1 := (M n).T.sup_tow hj hx
    have h2 := Real.sqrt_le_sqrt (hT n)
    rw [hQ]; linarith
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = Q + Qt := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; linarith
  have allb : ∀ n, ∀ j ≤ p + 4, ∀ x ∈ Icc (0:ℝ) 1, |(M n).T.D j x| ≤ Cb := fun n j hj x hx => by
    rcases Nat.lt_or_eq_of_le hj with h | h
    · have := lowb n j h x hx; rw [hCb]; linarith
    · rw [h]; have := topb n x hx; rw [hCb]; linarith
  have lipb : ∀ n, ∀ j < p + 4, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - (M n).T.D j y| ≤ Cb * |x - y| ^ (1:ℝ) := fun n j hj =>
    lip_of_deriv ((M n).T.cD j hj.le) ((M n).T.dD j hj) ((M n).T.cD (j + 1) (by omega))
      (fun t ht => allb n (j + 1) (by omega) t ht)
  have key := unif_subseq_fam (f := fun j n x => (M n).T.D j (clamp x)) (Cb := Cb)
    (C := Cb + C3) (a := fun j => if j = p + 4 then σ - 1/2 else 1) (p + 5)
    (fun j _ => by
      show 0 < (if j = p + 4 then σ - 1/2 else 1)
      split_ifs
      exacts [hα, one_pos])
    (fun j hj n => ((M n).T.cD j (by omega)).comp_continuous continuous_clamp clamp_mem)
    (fun j hj n x hx => by
      show |(M n).T.D j (clamp x)| ≤ Cb
      rw [clamp_of_mem hx]; exact allb n j (by omega) x hx)
    (fun j hj n x hx y hy => by
      show |(M n).T.D j (clamp x) - (M n).T.D j (clamp y)| ≤
        (Cb + C3) * |x - y| ^ (if j = p + 4 then σ - 1/2 else 1)
      rw [clamp_of_mem hx, clamp_of_mem hy]
      by_cases h : j = p + 4
      · rw [if_pos h, h]
        exact (hol n x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (abs_nonneg _) _))
      · rw [if_neg h]
        exact (lipb n j (by omega) x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (abs_nonneg _) _)))
  obtain ⟨φ, hφ, F, hF, hl⟩ := key
  refine ⟨φ, hφ, F, fun j hj => hF j (by omega), fun j hj ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl j (by omega) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have h := hN n hn x hx
  have e : (M (φ n)).T.D j (clamp x) = (M (φ n)).T.D j x := by rw [clamp_of_mem hx]
  rw [← e]; exact h

end PaperVerify.IM2

#print axioms PaperVerify.IM2.limit_fun_G
