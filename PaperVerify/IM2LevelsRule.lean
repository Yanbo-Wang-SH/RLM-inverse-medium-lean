import PaperVerify.IM2Levels

/-! # thm:simple — number of levels for `k_{n+1} = min(c k_n^κ, k_fin)`

With `κ' = (1+κ)/2`, `k₀ ≥ e` and `c k₀^{(κ-1)/2} ≥ 1`: as long as `k_{n+1} < k_fin` one has
`k_{n+1} = c k_n^κ ≥ k_n^{κ'}`, hence the number `N` of such levels satisfies
`N ≤ log log k_fin / log κ'`. -/

namespace PaperVerify.IM2

theorem levels_rule {κ c kfin : ℝ} (hκ : 1 < κ) (hc : 0 < c) (k : ℕ → ℝ) (N : ℕ)
    (hk0 : Real.exp 1 ≤ k 0) (hck : 1 ≤ c * k 0 ^ ((κ - 1) / 2)) (hfin : k 0 ≤ kfin)
    (hrule : ∀ n, k (n + 1) = min (c * k n ^ κ) kfin) (hlt : ∀ n, n < N → k (n + 1) < kfin) :
    (N : ℝ) ≤ Real.log (Real.log kfin) / Real.log ((1 + κ) / 2) := by
  have he : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) (by norm_num); linarith
  have h01 : 1 < k 0 := lt_of_lt_of_le he hk0
  have hkf : 0 < kfin := by linarith
  have hκ' : 1 < (1 + κ) / 2 := by linarith
  have hpos : ∀ n, 0 < k n := by
    intro n
    induction n with
    | zero => linarith
    | succ n ih => rw [hrule n]; exact lt_min (mul_pos hc (Real.rpow_pos_of_pos ih _)) hkf
  have hstep : ∀ n, n < N → k 0 ≤ k n → k n ^ ((1 + κ) / 2) ≤ k (n + 1) ∧ k 0 ≤ k (n + 1) := by
    intro n hn hmono
    have h1 : 1 ≤ k n := by linarith
    have e : k (n + 1) = c * k n ^ κ := by
      have h := hlt n hn
      rw [hrule n] at h ⊢
      rcases min_choice (c * k n ^ κ) kfin with h' | h'
      · exact h'
      · rw [h'] at h; exact absurd h (lt_irrefl _)
    have hsplit : k n ^ κ = k n ^ ((κ - 1) / 2) * k n ^ ((1 + κ) / 2) := by
      rw [← Real.rpow_add (hpos n)]; congr 1; ring
    have h2 : k 0 ^ ((κ - 1) / 2) ≤ k n ^ ((κ - 1) / 2) :=
      Real.rpow_le_rpow (by linarith) hmono (by linarith)
    have h3 : 1 ≤ c * k n ^ ((κ - 1) / 2) := hck.trans (mul_le_mul_of_nonneg_left h2 hc.le)
    have h4 : 0 < k n ^ ((1 + κ) / 2) := Real.rpow_pos_of_pos (hpos n) _
    have h5 : k n ^ ((1 + κ) / 2) ≤ k (n + 1) := by
      rw [e, hsplit, ← mul_assoc]
      nlinarith
    have h6 : k n ≤ k n ^ ((1 + κ) / 2) := by
      have := Real.rpow_le_rpow_of_exponent_le h1 hκ'.le
      rwa [Real.rpow_one] at this
    exact ⟨h5, by linarith⟩
  have hmono : ∀ n, n ≤ N → k 0 ≤ k n := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih => intro hn; exact (hstep n (by omega) (ih (by omega))).2
  have hgrow : ∀ n, n < N → k n ^ ((1 + κ) / 2) ≤ k (n + 1) :=
    fun n hn => (hstep n hn (hmono n hn.le)).1
  have hb := levels_bound hκ' k N hpos hk0 hgrow
  obtain ⟨hl1, -⟩ := levels_log hκ' k N hpos hk0 hgrow N le_rfl
  have hkN : k N ≤ kfin := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h]; exact hfin
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      exact (hlt m (Nat.lt_succ_self m)).le
  have h7 : Real.log (k N) ≤ Real.log kfin := Real.log_le_log (hpos N) hkN
  have h8 : Real.log (Real.log (k N)) ≤ Real.log (Real.log kfin) :=
    Real.log_le_log (by linarith) h7
  exact hb.trans (div_le_div_of_nonneg_right h8 (Real.log_pos hκ').le)

end PaperVerify.IM2

#print axioms PaperVerify.IM2.levels_rule
