import PaperVerify.IM2Main
import PaperVerify.IM2CorMain

/-! # thm:simple for the impedance data (`H^s` class, `s = 3 + σ`)

There are constants `ρ, c, C, k_♭, δ_*, C_J > 0` depending only on the class such that, for the
iterates of Algorithm alg:rlm (as in `thm_main_Hs`), if `‖q_init - q†‖₂ ≤ ρ`, `0 < δ ≤ δ_*`,
`k₀ ≥ k_♭`, `4^{J₀} δ ≥ C_J` (i.e. `J₀ ≥ log₄ C_J + log₄(1/δ)`), `α_n ≤ (β_n/Cs)²` and
`k_{n+1} ≤ c k_n^κ`, `κ = 2 - 1/s`, then `‖q_n - q†‖₂ ≤ C (δ + k_n^{-s})` for `n ≤ N`.
Obtained from `thm_main_Hs`, `cor_main_a`, `cor_main_b_s`.
The statement on the number of levels (`O(log log k_N)`) is not formalized here. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- **thm:simple** (`s = 3 + σ`). -/
theorem thm_simple_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ ρ c C kb δs CJ : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ kb ∧ 0 < δs ∧
      0 < CJ ∧
      ∀ (Md : MedHs σ) (y : ℝ → ℂ) (δ α₀ : ℝ) (N J₀ : ℕ) (kf α : ℕ → ℝ) (p q : ℕ → MedHs σ),
      Md.InZHs μ r R → Measurable y → 0 < δ → (∀ n, 1 ≤ kf n) →
      (∀ n, n ≤ N → ∀ k ∈ Ioc 0 (kf n), ‖y k - Fdat Md.q k‖ ≤ δ) →
      (∀ j, (p j).InZHs μ r R) → (∀ n, (q n).InZHs μ r R) →
      0 ≤ α₀ → α₀ ≤ (Cβ * kf 0 ^ (-(3 + σ)) / Cs) ^ 2 →
      (∀ j, j < J₀ →
        Ysq (kf 0) (objf y (p j).toMed (p (j + 1)).toMed) + α₀ * diffN (p j) (p (j + 1)) ≤
          Ysq (kf 0) (objf y (p j).toMed Md.toMed) + α₀ * diffN (p j) Md) →
      q 0 = p J₀ →
      (∀ n, n < N → 0 ≤ α (n + 1) ∧ α (n + 1) ≤ (Cβ * kf (n + 1) ^ (-(3 + σ)) / Cs) ^ 2 ∧
        Ysq (kf (n + 1)) (objf y (q n).toMed (q (n + 1)).toMed) +
            α (n + 1) * diffN (q n) (q (n + 1)) ≤
          Ysq (kf (n + 1)) (objf y (q n).toMed Md.toMed) + α (n + 1) * diffN (q n) Md) →
      L2d (p 0).toMed Md.toMed ≤ ρ → δ ≤ δs → kb ≤ kf 0 → CJ ≤ (4:ℝ) ^ J₀ * δ →
      (∀ n, n < N → kf (n + 1) ≤ c * kf n ^ (2 - 1 / (3 + σ))) →
      ∀ n, n ≤ N → L2d (q n).toMed Md.toMed ≤ C * (δ + kf n ^ (-(3 + σ))) := by
  obtain ⟨Cs, Cβ, A, hCs, hCβ, hA, HM⟩ := thm_main_Hs (R := R) hσ hμ r
  have hs : 0 < 3 + σ := by linarith
  have hκ : 1 < 2 - 1 / (3 + σ) := by
    have : 1 / (3 + σ) < 1 := by rw [div_lt_one hs]; linarith
    linarith
  have hκ1 : (2 - 1 / (3 + σ)) - 1 ≠ 0 := by linarith
  have hκ1p : 0 < (2 - 1 / (3 + σ)) - 1 := by linarith
  have ha : 0 ≤ 2 * Cs * A := by positivity
  have hMb0 : 0 ≤ Mb r R := Real.sqrt_nonneg _
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hγ1 : 0 < 2 * Real.sqrt 2 * Cs := by positivity
  have hγ2 : 0 ≤ 2 * Cβ * Mb r R := by positivity
  have hB : 0 < 4 * (2 * Cs * A) + 1 := by linarith
  obtain ⟨ρ, hρdef, hρ⟩ : ∃ ρ : ℝ, ρ = (4 * (2 * Cs * A) + 1) ^ (-(1 / ((2 - 1 / (3 + σ)) - 1)))
      ∧ 0 < ρ := ⟨_, rfl, Real.rpow_pos_of_pos hB _⟩
  have hr : 2 * Cs * A * ρ ^ ((2 - 1 / (3 + σ)) - 1) ≤ 1 / 4 := by
    rw [hρdef, ← Real.rpow_mul hB.le,
      show -(1 / ((2 - 1 / (3 + σ)) - 1)) * ((2 - 1 / (3 + σ)) - 1) = -1 by
        rw [neg_mul, one_div, inv_mul_cancel₀ hκ1],
      Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hB]
    linarith
  obtain ⟨kb, δ1, hkb, hδ1, HF0⟩ := cor_main_a hρ hγ1.le hγ2 hs
  obtain ⟨c', c, hc', hc, HF1⟩ := cor_main_b_s ha hκ hγ1.le hγ2 hs
  have hδ2 : 0 < c' ^ (1 / ((2 - 1 / (3 + σ)) - 1)) := Real.rpow_pos_of_pos hc' _
  refine ⟨Cs, Cβ, ρ, c, 2 * (2 * Real.sqrt 2 * Cs) + 2 * (2 * Cβ * Mb r R) + 1, kb,
    min δ1 (c' ^ (1 / ((2 - 1 / (3 + σ)) - 1))), 3 * ρ / (2 * (2 * Real.sqrt 2 * Cs)),
    hCs, hCβ, hρ, hc, by positivity, hkb, lt_min hδ1 hδ2, by positivity, ?_⟩
  intro Md y δ α₀ N J₀ kf α p q hMd hy hδ hk hnoise hp hq hα0 hα0' hlev0 hq0 hlev hinit hδle
    hk0 hJ0 hgrow n hn
  have hδa : δ ≤ δ1 := hδle.trans (min_le_left _ _)
  have hδb : δ ≤ c' ^ (1 / ((2 - 1 / (3 + σ)) - 1)) := hδle.trans (min_le_right _ _)
  have hkr : ∀ m, 0 ≤ kf m ^ (-(3 + σ)) := fun m => Real.rpow_nonneg (by linarith [hk m]) _
  have e : ∀ m, 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf m ^ (-(3 + σ))) * Mb r R =
      2 * Real.sqrt 2 * Cs * δ + 2 * Cβ * Mb r R * kf m ^ (-(3 + σ)) := fun m => by ring
  -- (F0)
  have hF0 : 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(3 + σ))) * Mb r R ≤ 3 / 4 * ρ := by
    rw [e 0]; exact HF0 (kf 0) δ hk0 hδ.le hδa
  -- (F1)
  have hδc : δ ^ ((2 - 1 / (3 + σ)) - 1) ≤ c' := by
    calc δ ^ ((2 - 1 / (3 + σ)) - 1)
        ≤ (c' ^ (1 / ((2 - 1 / (3 + σ)) - 1))) ^ ((2 - 1 / (3 + σ)) - 1) :=
          Real.rpow_le_rpow hδ.le hδb hκ1p.le
      _ = c' := by
          rw [← Real.rpow_mul hc'.le,
            show 1 / ((2 - 1 / (3 + σ)) - 1) * ((2 - 1 / (3 + σ)) - 1) = 1 by
              rw [one_div, inv_mul_cancel₀ hκ1],
            Real.rpow_one]
  have hF1 : ∀ n, n < N →
      2 * Cs * A * (2 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(3 + σ))) * Mb r R)) ^
          (2 - 1 / (3 + σ)) ≤
        2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf (n + 1) ^ (-(3 + σ))) * Mb r R := by
    intro m hm
    rw [e m, e (m + 1)]
    exact HF1 δ (kf m) (kf (m + 1)) hδ.le hδc (by linarith [hk m]) (by linarith [hk (m + 1)])
      (hgrow m hm)
  -- startup
  have h4 : (0:ℝ) < 4 ^ J₀ := by positivity
  have hJ : (1 / 4 : ℝ) ^ J₀ * ρ ≤
      2 / 3 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(3 + σ))) * Mb r R) := by
    rw [one_div_pow, one_div, inv_mul_le_iff₀ h4]
    rw [div_le_iff₀ (by positivity)] at hJ0
    have t : 0 ≤ (4:ℝ) ^ J₀ * (2 * (Cβ * kf 0 ^ (-(3 + σ))) * Mb r R) :=
      mul_nonneg h4.le (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCβ (hkr 0))) hMb0)
    nlinarith
  have key := HM Md y δ ρ α₀ N J₀ kf α p q hMd hy hδ.le hk hnoise hp hq hα0 hα0' hlev0 hq0
    hlev hr hinit hF0 hF1 hJ n hn
  have t1 : 0 ≤ 2 * Cβ * Mb r R * δ := mul_nonneg hγ2 hδ.le
  have t2 : 0 ≤ 2 * Real.sqrt 2 * Cs * kf n ^ (-(3 + σ)) := mul_nonneg hγ1.le (hkr n)
  have t3 : 0 ≤ δ + kf n ^ (-(3 + σ)) := add_nonneg hδ.le (hkr n)
  refine key.trans ?_
  nlinarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_simple_Hs
