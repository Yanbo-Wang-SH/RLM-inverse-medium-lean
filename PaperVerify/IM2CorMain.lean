import PaperVerify.RLMStep

/-! # cor:main (a), (b) with `b_n = γ₁ δ + γ₂ k_n^{-s}`

(a) `k₀ ≥ k_♭`, `δ ≤ δ_*` imply (F0): `b₀ ≤ (3/4) r`.
(b) `δ^{κ-1} ≤ c'` and `k_{n+1} ≤ c k_n^κ` imply (F1): `a (2 b_n)^κ ≤ b_{n+1}`.
Here `a, r, γ₁, γ₂, s, κ` are arbitrary (`κ > 1`, `s > 0`); in the paper `κ = 2 - 1/s`.
(c) is `cor_main_c` of `RLMStep.lean` with `K = k_N^{-s}`, `C = c̄^{-s}`. -/

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- **cor:main (a)**. -/
theorem cor_main_a {γ₁ γ₂ r s : ℝ} (hr : 0 < r) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hs : 0 < s) :
    ∃ kf δs : ℝ, 1 ≤ kf ∧ 0 < δs ∧ ∀ k₀ δ : ℝ, kf ≤ k₀ → 0 ≤ δ → δ ≤ δs →
      γ₁ * δ + γ₂ * k₀ ^ (-s) ≤ 3 / 4 * r := by
  obtain ⟨B, hB, hB1⟩ : ∃ B : ℝ, B = 2 * γ₂ / r + 1 ∧ 1 ≤ B :=
    ⟨_, rfl, by have : 0 ≤ 2 * γ₂ / r := by positivity
                linarith⟩
  have hB0 : 0 < B := by linarith
  have hkf1 : 1 ≤ B ^ (1 / s) := Real.one_le_rpow hB1 (by positivity)
  refine ⟨B ^ (1 / s), r / (4 * (γ₁ + 1)), hkf1, by positivity, fun k₀ δ hk hδ0 hδ => ?_⟩
  have hkf0 : 0 < B ^ (1 / s) := by linarith
  have h1 : γ₁ * δ ≤ r / 4 := by
    calc γ₁ * δ ≤ γ₁ * (r / (4 * (γ₁ + 1))) := mul_le_mul_of_nonneg_left hδ hγ₁
      _ = r / 4 * (γ₁ / (γ₁ + 1)) := by field_simp
      _ ≤ r / 4 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = r / 4 := mul_one _
  have h2 : k₀ ^ (-s) ≤ B⁻¹ := by
    calc k₀ ^ (-s) ≤ (B ^ (1 / s)) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos hkf0 hk (by linarith)
      _ = B⁻¹ := by
          rw [← Real.rpow_mul hB0.le, show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one]
  have h3 : γ₂ * B⁻¹ ≤ r / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hB0, hB]
    have : r / 2 * (2 * γ₂ / r + 1) = γ₂ + r / 2 := by field_simp
    linarith
  have h4 : γ₂ * k₀ ^ (-s) ≤ γ₂ * B⁻¹ := mul_le_mul_of_nonneg_left h2 hγ₂
  linarith

/-- **cor:main (b)** with exponent `s`. -/
theorem cor_main_b_s {a κ γ₁ γ₂ s : ℝ} (ha : 0 ≤ a) (hκ : 1 < κ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hs : 0 < s) :
    ∃ c' c : ℝ, 0 < c' ∧ 0 < c ∧ ∀ δ k k' : ℝ, 0 ≤ δ → δ ^ (κ - 1) ≤ c' → 0 < k → 0 < k' →
      k' ≤ c * k ^ κ →
      a * (2 * (γ₁ * δ + γ₂ * k ^ (-s))) ^ κ ≤ γ₁ * δ + γ₂ * k' ^ (-s) := by
  have h2p : 0 ≤ a * (2:ℝ) ^ (2 * κ - 1) := mul_nonneg ha (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨G1, hG1, hG10⟩ : ∃ G1 : ℝ, G1 = a * 2 ^ (2 * κ - 1) * γ₁ ^ (κ - 1) ∧ 0 ≤ G1 :=
    ⟨_, rfl, mul_nonneg h2p (Real.rpow_nonneg hγ₁ _)⟩
  obtain ⟨G, hG, hG0⟩ : ∃ G : ℝ, G = a * 2 ^ (2 * κ - 1) * γ₂ ^ (κ - 1) ∧ 0 ≤ G :=
    ⟨_, rfl, mul_nonneg h2p (Real.rpow_nonneg hγ₂ _)⟩
  have hGp : 0 < G + 1 := by linarith
  refine ⟨1 / (G1 + 1), (G + 1) ^ (-(1 / s)), by positivity, Real.rpow_pos_of_pos hGp _,
    fun δ k k' hδ hδc hk hk' hkk => ?_⟩
  have hkκ : 0 < k ^ κ := Real.rpow_pos_of_pos hk _
  have hks : 0 < k ^ (-s) := Real.rpow_pos_of_pos hk _
  refine cor_main_b a κ (γ₁ * δ) (γ₂ * k ^ (-s)) (γ₁ * δ) (γ₂ * k' ^ (-s)) ha hκ.le
    (mul_nonneg hγ₁ hδ) (mul_nonneg hγ₂ hks.le) ?_ ?_
  · refine cor_main_b_delta a κ γ₁ δ ha hγ₁ hδ hκ ?_
    rw [← hG1]
    calc G1 * δ ^ (κ - 1) ≤ G1 * (1 / (G1 + 1)) := mul_le_mul_of_nonneg_left hδc hG10
      _ = G1 / (G1 + 1) := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  · -- the frequency term
    have e1 : (γ₂ * k ^ (-s)) ^ κ = γ₂ ^ (κ - 1) * γ₂ * k ^ (-(s * κ)) := by
      rw [Real.mul_rpow hγ₂ hks.le, ← Real.rpow_mul hk.le, show -s * κ = -(s * κ) by ring]
      congr 1
      calc γ₂ ^ κ = γ₂ ^ ((κ - 1) + 1) := by rw [sub_add_cancel]
        _ = γ₂ ^ (κ - 1) * γ₂ ^ (1:ℝ) := Real.rpow_add' hγ₂ (by linarith)
        _ = γ₂ ^ (κ - 1) * γ₂ := by rw [Real.rpow_one]
    have e2 : (G + 1) * k ^ (-(s * κ)) ≤ k' ^ (-s) := by
      calc (G + 1) * k ^ (-(s * κ)) = ((G + 1) ^ (-(1 / s)) * k ^ κ) ^ (-s) := by
            rw [Real.mul_rpow (Real.rpow_pos_of_pos hGp _).le hkκ.le, ← Real.rpow_mul hGp.le,
              ← Real.rpow_mul hk.le, show -(1 / s) * -s = 1 by field_simp, Real.rpow_one,
              show κ * -s = -(s * κ) by ring]
        _ ≤ k' ^ (-s) := Real.rpow_le_rpow_of_nonpos hk' hkk (by linarith)
    have hkk0 : 0 ≤ k ^ (-(s * κ)) := Real.rpow_nonneg hk.le _
    calc a * 2 ^ (2 * κ - 1) * (γ₂ * k ^ (-s)) ^ κ = γ₂ * (G * k ^ (-(s * κ))) := by
          rw [e1, hG]; ring
      _ ≤ γ₂ * ((G + 1) * k ^ (-(s * κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hkk0) hγ₂
      _ ≤ γ₂ * k' ^ (-s) := mul_le_mul_of_nonneg_left e2 hγ₂

end PaperVerify.IM2

#print axioms PaperVerify.IM2.cor_main_a
#print axioms PaperVerify.IM2.cor_main_b_s
