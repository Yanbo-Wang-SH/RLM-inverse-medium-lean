import PaperVerify.IM2Step
import PaperVerify.RLMConvergence

/-! # thm:main for the impedance data (`H^s` class, `s = 3 + σ`)

The iterates of Algorithm alg:rlm: `p 0 = q_init`, `p (j+1)` an update of `p j` on the band
`(0, k₀]` (`j < J₀`), `q 0 = p J₀`, `q (n+1)` an update of `q n` on the band `(0, k_{n+1}]`.
An update `w` of `v` on `(0,K]` with parameter `α` enters through
`‖DF(v)(w-v)+F(v)-y‖²_{Y_K} + α‖w-v‖²_{H^s} ≤ ‖DF(v)(q†-v)+F(v)-y‖²_{Y_K} + α‖q†-v‖²_{H^s}`,
which holds for a minimizer over `Z` because `q† ∈ Z`.
With `a = 2 Cs A`, `κ = 2 - 1/s`, `b_n = 2√2 Cs δ + 2 Cβ k_n^{-s} M`, a radius `ρ` with
`a ρ^{κ-1} ≤ 1/4`, (F0), (F1) and `4^{-J₀} ρ ≤ (2/3) b₀`: `‖q_n - q†‖₂ ≤ 2 b_n`, `n ≤ N`.
The constants `Cs, Cβ, A` depend only on the class; (A1) is thm:sharp, (A2) is cor:rem. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- **thm:main** (`s = 3 + σ`). -/
theorem thm_main_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ A : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ A ∧
      ∀ (Md : MedHs σ) (y : ℝ → ℂ) (δ ρ α₀ : ℝ) (N J₀ : ℕ) (kf α : ℕ → ℝ)
        (p q : ℕ → MedHs σ),
      Md.InZHs μ r R → Measurable y → 0 ≤ δ → (∀ n, 1 ≤ kf n) →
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
      2 * Cs * A * ρ ^ ((2 - 1 / (3 + σ)) - 1) ≤ 1 / 4 →
      L2d (p 0).toMed Md.toMed ≤ ρ →
      2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(3 + σ))) * Mb r R ≤ 3 / 4 * ρ →
      (∀ n, n < N →
        2 * Cs * A * (2 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(3 + σ))) * Mb r R)) ^
            (2 - 1 / (3 + σ)) ≤
          2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf (n + 1) ^ (-(3 + σ))) * Mb r R) →
      (1 / 4 : ℝ) ^ J₀ * ρ ≤
        2 / 3 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(3 + σ))) * Mb r R) →
      ∀ n, n ≤ N → L2d (q n).toMed Md.toMed ≤
        2 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(3 + σ))) * Mb r R) := by
  obtain ⟨Cs, Cβ, A, hCs, hCβ, hA, HS⟩ := step_Hs (R := R) hσ hμ r
  refine ⟨Cs, Cβ, A, hCs, hCβ, hA, ?_⟩
  intro Md y δ ρ α₀ N J₀ kf α p q hMd hy hδ hk hnoise hp hq hα0 hα0' hlev0 hq0 hlev hr he0
    hF0 hF1 hJ
  have hκ : 1 < 2 - 1 / (3 + σ) := by
    have : 1 / (3 + σ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hMb0 : 0 ≤ Mb r R := Real.sqrt_nonneg _
  have hb : ∀ n, 0 ≤ 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(3 + σ))) * Mb r R := by
    intro n
    have h1 : 0 ≤ kf n ^ (-(3 + σ)) := Real.rpow_nonneg (by linarith [hk n]) _
    have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    positivity
  have ha : 0 ≤ 2 * Cs * A := by positivity
  have hL0 : ∀ a b : Med, 0 ≤ L2d a b := fun a b => Real.sqrt_nonneg _
  refine rlm_main (2 * Cs * A) (2 - 1 / (3 + σ)) ρ
    (fun n => 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(3 + σ))) * Mb r R) N J₀
    (fun j => if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0)
    (fun n => L2d (q n).toMed Md.toMed) ha hκ hr hb ?_ (fun n => hL0 _ _) ?_ ?_ ?_ ?_ hF0 hF1 hJ
  · intro j
    show 0 ≤ (if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0)
    split_ifs
    · exact hL0 _ _
    · exact le_rfl
  · intro j
    show (if j + 1 ≤ J₀ then L2d (p (j + 1)).toMed Md.toMed else 0) ≤
      2 * Cs * A * (if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0) ^ (2 - 1 / (3 + σ)) +
        (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(3 + σ))) * Mb r R)
    by_cases h : j + 1 ≤ J₀
    · have hj : j ≤ J₀ := by omega
      rw [if_pos h, if_pos hj]
      exact HS (p j) (p (j + 1)) Md (hp j) (hp (j + 1)) hMd y (kf 0) δ α₀ hy (hk 0) hδ
        (hnoise 0 (Nat.zero_le N)) hα0 hα0' (hlev0 j (by omega))
    · rw [if_neg h]
      have h1 : 0 ≤ (if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0) ^ (2 - 1 / (3 + σ)) := by
        apply Real.rpow_nonneg
        split_ifs
        · exact hL0 _ _
        · exact le_rfl
      have := hb 0
      have := mul_nonneg ha h1
      linarith
  · show (if 0 ≤ J₀ then L2d (p 0).toMed Md.toMed else 0) ≤ ρ
    rw [if_pos (Nat.zero_le J₀)]; exact he0
  · show L2d (q 0).toMed Md.toMed = (if J₀ ≤ J₀ then L2d (p J₀).toMed Md.toMed else 0)
    rw [if_pos le_rfl, hq0]
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := hlev n hn
    exact HS (q n) (q (n + 1)) Md (hq n) (hq (n + 1)) hMd y (kf (n + 1)) δ (α (n + 1)) hy
      (hk (n + 1)) hδ (hnoise (n + 1) (by omega)) h1 h2 h3

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_main_Hs
