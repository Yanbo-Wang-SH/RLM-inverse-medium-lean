import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # thm:simple — the number of levels is `O(log log k_N)`

If `k₀ ≥ e` and `k_{n+1} ≥ k_n^{κ'}` for `n < N` with `κ' > 1` (in the paper
`k_{n+1} = c k_n^κ ≥ k_n^{κ'}`, `κ' = (1+κ)/2`, once `c k_♭^{κ-κ'} ≥ 1`), then
`log k_N ≥ κ'^N log k₀`, hence `N ≤ log(log k_N) / log κ'`. -/

namespace PaperVerify.IM2

lemma levels_log {κ' : ℝ} (hκ : 1 < κ') (k : ℕ → ℝ) (N : ℕ) (hpos : ∀ n, 0 < k n)
    (hk0 : Real.exp 1 ≤ k 0) (hgrow : ∀ n, n < N → k n ^ κ' ≤ k (n + 1)) :
    ∀ n, n ≤ N → 1 ≤ Real.log (k n) ∧ κ' ^ n * Real.log (k 0) ≤ Real.log (k n) := by
  have h0 : 1 ≤ Real.log (k 0) := by
    have := Real.log_le_log (Real.exp_pos 1) hk0
    rwa [Real.log_exp] at this
  intro n
  induction n with
  | zero => intro _; exact ⟨h0, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have h1 : κ' * Real.log (k n) ≤ Real.log (k (n + 1)) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos (hpos n) κ') (hgrow n (by omega))
      rwa [Real.log_rpow (hpos n)] at this
    have hκ0 : 0 ≤ κ' := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith
    · calc κ' ^ (n + 1) * Real.log (k 0) = κ' * (κ' ^ n * Real.log (k 0)) := by ring
        _ ≤ κ' * Real.log (k n) := mul_le_mul_of_nonneg_left ih2 hκ0
        _ ≤ _ := h1

/-- the number of levels is at most `log(log k_N) / log κ'` -/
theorem levels_bound {κ' : ℝ} (hκ : 1 < κ') (k : ℕ → ℝ) (N : ℕ) (hpos : ∀ n, 0 < k n)
    (hk0 : Real.exp 1 ≤ k 0) (hgrow : ∀ n, n < N → k n ^ κ' ≤ k (n + 1)) :
    (N : ℝ) ≤ Real.log (Real.log (k N)) / Real.log κ' := by
  obtain ⟨-, h2⟩ := levels_log hκ k N hpos hk0 hgrow N le_rfl
  obtain ⟨h0, -⟩ := levels_log hκ k N hpos hk0 hgrow 0 (Nat.zero_le N)
  have hκN : 0 < κ' ^ N := pow_pos (by linarith) N
  have h3 : κ' ^ N ≤ Real.log (k N) := by nlinarith
  have h4 := Real.log_le_log hκN h3
  rw [Real.log_pow] at h4
  rw [le_div_iff₀ (Real.log_pos hκ)]
  exact h4

end PaperVerify.IM2

#print axioms PaperVerify.IM2.levels_bound
