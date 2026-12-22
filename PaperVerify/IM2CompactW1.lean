import PaperVerify.IM2WeakL2
import PaperVerify.IM2MinimizerG
import PaperVerify.IM2ClassW

/-! # compactness of the class `Z` for integer `s = p + 4` (weak top derivative),
part 1: a common uniformly convergent subsequence for the levels `D_0, …, D_{p+3}`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- `u' = g ∈ L²` in the weak sense gives `(u(y) - u(x))² ≤ (y - x) ∫₀¹ g²` -/
lemma holder_half {u g : ℝ → ℝ} (hw : WDer u g 0 1) (hi : IntervalIntegrable g volume 0 1)
    (hi2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    (u y - u x) ^ 2 ≤ (y - x) * ∫ t in (0:ℝ)..1, g t ^ 2 := by
  have sub : uIcc x y ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 hy.2
  have hi' := hi.mono_set sub
  have hi2' := hi2.mono_set sub
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = y - x := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ t in x..y, |g t| := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : ℝ, U2 = ∫ t in x..y, g t ^ 2 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]; exact intervalIntegral.integral_nonneg hxy fun _ _ => abs_nonneg _
  have hVsq : V ^ 2 ≤ ε * U2 := by
    have hsq' : IntervalIntegrable (fun t => g t * g t) volume x y := by
      simpa only [sq] using hi2'
    have h := PaperVerify.Interp.cs_interval (f := fun t => |g t|) (g := fun _ => (1:ℝ)) hxy
      (by simpa only [abs_mul_abs_self] using hsq') intervalIntegrable_const
      (by simpa only [mul_one] using hi'.abs)
    simp only [mul_one, abs_mul_abs_self, intervalIntegral.integral_const, smul_eq_mul] at h
    have e : ∫ t in x..y, g t * g t = U2 := by
      rw [hU2]; exact intervalIntegral.integral_congr fun t _ => by ring
    rw [e, ← hV, ← hε] at h
    linarith
  have hU : U2 ≤ ∫ t in (0:ℝ)..1, g t ^ 2 := by
    rw [hU2]
    exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (Filter.Eventually.of_forall fun t => sq_nonneg _) hi2
  have habs : |u y - u x| ≤ V := by
    rw [hw x hx y hy hxy, hV]
    exact intervalIntegral.abs_integral_le_integral_abs hxy
  have h1 : (u y - u x) ^ 2 ≤ V ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2 := mul_le_mul_of_nonneg_left hU hε0
  rw [← hε]
  linarith

theorem limit_fun_W {p : ℕ} {μ R : ℝ} (r : RefW p) (M : ℕ → MedW p)
    (hZ : ∀ n, (M n).InZW μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℕ → ℝ → ℝ,
      (∀ j ≤ p + 3, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
        (∀ x, 1 ≤ x → F j x = F j 1)) ∧
      ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
        |(M (φ n)).T.D j x - F j x| ≤ ε := by
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 2 * R ^ 2 + 2 * r.nsq := ⟨_, rfl⟩
  have hN20 : 0 ≤ N2 := by rw [hN2]; have := r.nsq_nonneg; positivity
  have hT : ∀ n, (M n).T.nsq ≤ N2 := fun n => by
    have h1 : (M n).T.nsq ≤ 2 * (M n).dist2 r + 2 * r.nsq := (M n).nsq_le r
    have := (hZ n).dist
    rw [hN2]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * Real.sqrt N2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have allb : ∀ n, ∀ j ≤ p + 3, ∀ x ∈ Icc (0:ℝ) 1, |(M n).T.D j x| ≤ Q := fun n j hj x hx => by
    have h1 := (M n).T.sup_tow (j := j) (by omega) hx
    have h2 := Real.sqrt_le_sqrt (hT n)
    rw [hQ]; linarith
  have lipb : ∀ n, ∀ j < p + 3, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - (M n).T.D j y| ≤ Q * |x - y| ^ (1:ℝ) := fun n j hj =>
    lip_of_deriv ((M n).T.cD j hj.le) ((M n).T.dD j hj) ((M n).T.cD (j + 1) (by omega))
      (fun t ht => allb n (j + 1) (by omega) t ht)
  have hol : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |(M n).T.D (p + 3) x - (M n).T.D (p + 3) y| ≤ Q * |x - y| ^ ((1:ℝ) / 2) := by
    intro n x hx y hy
    have main : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
        |(M n).T.D (p + 3) b - (M n).T.D (p + 3) a| ≤ Q * (b - a) ^ ((1:ℝ) / 2) := by
      intro a ha b hb hab
      have h1 := holder_half (M n).T.wTop (M n).T.iTop (M n).T.iTop2 ha hb hab
      have h2 := ((M n).T.term_le (j := p + 4) le_rfl).trans (hT n)
      have hba : 0 ≤ b - a := by linarith
      have h3 : ((M n).T.D (p + 3) b - (M n).T.D (p + 3) a) ^ 2 ≤ (b - a) * N2 :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hba)
      have h4 := Real.abs_le_sqrt h3
      rw [Real.sqrt_mul hba, Real.sqrt_eq_rpow (b - a)] at h4
      have h5 : (b - a) ^ ((1:ℝ) / 2) * Real.sqrt N2 ≤ Q * (b - a) ^ ((1:ℝ) / 2) := by
        rw [hQ]
        nlinarith [Real.rpow_nonneg hba ((1:ℝ) / 2), Real.sqrt_nonneg N2,
          mul_nonneg (Real.rpow_nonneg hba ((1:ℝ) / 2)) (Real.sqrt_nonneg N2)]
      linarith
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
      exact main x hx y hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact main y hy x hx h
  have key := unif_subseq_fam (f := fun j n x => (M n).T.D j (clamp x)) (Cb := Q) (C := Q)
    (a := fun j => if j = p + 3 then (1:ℝ) / 2 else 1) (p + 4)
    (fun j _ => by
      show 0 < (if j = p + 3 then (1:ℝ) / 2 else 1)
      split_ifs
      exacts [by norm_num, one_pos])
    (fun j hj n => ((M n).T.cD j (by omega)).comp_continuous continuous_clamp clamp_mem)
    (fun j hj n x hx => by
      show |(M n).T.D j (clamp x)| ≤ Q
      rw [clamp_of_mem hx]; exact allb n j (by omega) x hx)
    (fun j hj n x hx y hy => by
      show |(M n).T.D j (clamp x) - (M n).T.D j (clamp y)| ≤
        Q * |x - y| ^ (if j = p + 3 then (1:ℝ) / 2 else 1)
      rw [clamp_of_mem hx, clamp_of_mem hy]
      by_cases h : j = p + 3
      · rw [if_pos h, h]; exact hol n x hx y hy
      · rw [if_neg h]; exact lipb n j (by omega) x hx y hy)
  obtain ⟨φ, hφ, F, hF, hl⟩ := key
  refine ⟨φ, hφ, F, fun j hj => hF j (by omega), fun j hj ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl j (by omega) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have h := hN n hn x hx
  have e : (M (φ n)).T.D j (clamp x) = (M (φ n)).T.D j x := by rw [clamp_of_mem hx]
  rw [← e]; exact h

end PaperVerify.IM2

#print axioms PaperVerify.IM2.limit_fun_W
