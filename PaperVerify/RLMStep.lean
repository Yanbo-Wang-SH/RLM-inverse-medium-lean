/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem

  本文件形式化：
    * Lemma `lem:step`：约束 Gauss–Newton 一步的误差估计（在抽象赋范空间中）；
    * Corollary `cor:main` (a)(b)(c) 的代数部分。

  `lem:step` 的形式化方式：
    * `X` 为参数空间，其范数即论文中的 L² 范数；`s : X → ℝ` 表示 H^s 范数
      （只用到非负性，以及 Z 在 H^s 中有界：s(z-v) ≤ M、s(v⁺-z) ≤ M）；
    * `Y` 为数据空间，`D = DF(v)` 为线性映射，`Fv = F(v)`、`Fz = F(z)`、`y` 为观测数据；
    * 极小性只用到「v⁺ 处的目标函数值 ≤ z 处的值」，即假设 `hmin`；
    * (A1)(A2) 只在用到的两个点上作为假设。
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalitiesPow

open Real

namespace PaperVerify.RLM

/-- `x ≥ 0`、`B ≥ 0`、`x² ≤ B²` ⇒ `x ≤ B`。 -/
private lemma nonneg_le_of_sq_le {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) :
    x ≤ B :=
  (pow_le_pow_iff_left₀ hx hB (by norm_num : (2:ℕ) ≠ 0)).mp h

/-- **Lemma `lem:step`.** 若 `0 ≤ α ≤ (β/C_s)²`，则
`‖v⁺ - z‖ ≤ 2 C_s A ‖v - z‖^κ + (2 C_s η + 2 β M)`。 -/
theorem step {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : X →ₗ[ℝ] Y) (s : X → ℝ) (Fv Fz y : Y) (v z vp : X)
    (Cs β A κ η M α : ℝ)
    (hCs : 0 < Cs) (hβ : 0 ≤ β) (hα0 : 0 ≤ α) (hα : α ≤ (β / Cs) ^ 2)
    (hs0 : ∀ w, 0 ≤ s w) (hM1 : s (z - v) ≤ M) (hM2 : s (vp - z) ≤ M)
    -- (A1)，在 h = v⁺ - z 处
    (hA1 : ‖vp - z‖ ≤ Cs * ‖D (vp - z)‖ + β * s (vp - z))
    -- (A2)，在 ṽ = z 处：‖F(z) - F(v) - DF(v)(z - v)‖ = ‖F(v) - F(z) - DF(v)(v - z)‖
    (hA2 : ‖Fv - Fz - D (v - z)‖ ≤ A * ‖v - z‖ ^ κ)
    (hη : ‖y - Fz‖ ≤ η)
    -- v⁺ 是极小元，z 可行：目标函数在 v⁺ 处的值不超过在 z 处的值
    (hmin : ‖D (vp - v) + Fv - y‖ ^ 2 + α * s (vp - v) ^ 2
        ≤ ‖D (z - v) + Fv - y‖ ^ 2 + α * s (z - v) ^ 2) :
    ‖vp - z‖ ≤ 2 * Cs * A * ‖v - z‖ ^ κ + (2 * Cs * η + 2 * β * M) := by
  -- 记号：N = F(v) - F(z) - DF(v)(v - z)，ξ = y - F(z)，w = N - ξ，u = DF(v)(v⁺ - z)
  have e1 : D (z - v) + Fv - y = (Fv - Fz - D (v - z)) - (y - Fz) := by
    rw [show z - v = -(v - z) by abel, map_neg]; abel
  have e2 : D (vp - v) + Fv - y = D (vp - z) + ((Fv - Fz - D (v - z)) - (y - Fz)) := by
    rw [show vp - v = (vp - z) - (v - z) by abel, map_sub]; abel
  rw [e1, e2] at hmin
  set w : Y := (Fv - Fz - D (v - z)) - (y - Fz) with hw_def
  set u : Y := D (vp - z) with hu_def
  set P : ℝ := A * ‖v - z‖ ^ κ + η with hP_def
  have hw : ‖w‖ ≤ P := (norm_sub_le _ _).trans (add_le_add hA2 hη)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hw
  have hM0 : 0 ≤ M := (hs0 _).trans hM1
  -- ‖u + w‖² ≤ P² + α M²
  have hs2 : s (z - v) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hs0 _) hM1 2
  have hw2 : ‖w‖ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hvp : 0 ≤ α * s (vp - v) ^ 2 := mul_nonneg hα0 (sq_nonneg _)
  have hαM : α * s (z - v) ^ 2 ≤ α * M ^ 2 := mul_le_mul_of_nonneg_left hs2 hα0
  -- t = √α
  set t : ℝ := Real.sqrt α with ht_def
  have ht0 : 0 ≤ t := Real.sqrt_nonneg α
  have ht2 : t ^ 2 = α := Real.sq_sqrt hα0
  have hCst : Cs * t ≤ β := by
    have h1 : t ≤ β / Cs := by
      have := Real.sqrt_le_sqrt hα
      rwa [Real.sqrt_sq (div_nonneg hβ hCs.le)] at this
    have h2 : Cs * (β / Cs) = β := by field_simp
    calc Cs * t ≤ Cs * (β / Cs) := mul_le_mul_of_nonneg_left h1 hCs.le
      _ = β := h2
  have huw2 : ‖u + w‖ ^ 2 ≤ (P + t * M) ^ 2 := by
    have h0 : 0 ≤ P * t * M := mul_nonneg (mul_nonneg hP0 ht0) hM0
    have hαt : α * M ^ 2 = t ^ 2 * M ^ 2 := by rw [ht2]
    nlinarith [h0, hαt, hmin, hvp, hαM, hw2]
  have huw : ‖u + w‖ ≤ P + t * M :=
    nonneg_le_of_sq_le (norm_nonneg _) (by positivity) huw2
  -- ‖u‖ ≤ ‖u + w‖ + ‖w‖ ≤ 2P + tM
  have hu : ‖u‖ ≤ 2 * P + t * M := by
    have : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by
      calc ‖u‖ = ‖(u + w) - w‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖u + w‖ + ‖w‖ := norm_sub_le _ _
    linarith
  -- 代入 (A1)
  have h1 : Cs * ‖u‖ ≤ Cs * (2 * P + t * M) := mul_le_mul_of_nonneg_left hu hCs.le
  have h2 : β * s (vp - z) ≤ β * M := mul_le_mul_of_nonneg_left hM2 hβ
  have h3 : Cs * t * M ≤ β * M := mul_le_mul_of_nonneg_right hCst hM0
  have hA1' : ‖vp - z‖ ≤ Cs * ‖u‖ + β * s (vp - z) := hA1
  rw [hP_def] at h1
  nlinarith [h1, h2, h3, hA1']

/-- 实数版的 `(x + y)^κ ≤ 2^(κ-1) (x^κ + y^κ)`（κ ≥ 1）。 -/
lemma add_rpow_le_two_mul {x y κ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hκ : 1 ≤ κ) :
    (x + y) ^ κ ≤ 2 ^ (κ - 1) * (x ^ κ + y ^ κ) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hκ
  have h' := (NNReal.coe_le_coe).mpr h
  simp only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_ofNat] at h'
  exact h'

/-- **Corollary `cor:main`(b)，代数核心。**
设 `b_n = x + y`（x = γ₁δ，y = γ₂ k_n^{-3/2}）。若
`a 2^{2κ-1} x^κ ≤ x'` 且 `a 2^{2κ-1} y^κ ≤ y'`（论文中 x' = γ₁δ，y' = γ₂ k_{n+1}^{-3/2}），
则 `a (2 b_n)^κ ≤ x' + y' = b_{n+1}`，即条件 (F1) 成立。 -/
theorem cor_main_b (a κ x y x' y' : ℝ) (ha : 0 ≤ a) (hκ : 1 ≤ κ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : a * 2 ^ (2 * κ - 1) * x ^ κ ≤ x')
    (h2 : a * 2 ^ (2 * κ - 1) * y ^ κ ≤ y') :
    a * (2 * (x + y)) ^ κ ≤ x' + y' := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  have hsplit : (2 * (x + y)) ^ κ = 2 ^ κ * (x + y) ^ κ :=
    Real.mul_rpow (by norm_num) hxy
  have hpow : (2:ℝ) ^ κ * 2 ^ (κ - 1) = 2 ^ (2 * κ - 1) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; ring_nf
  have hconv := add_rpow_le_two_mul hx hy hκ
  have h2κ : (0:ℝ) ≤ 2 ^ κ := Real.rpow_nonneg (by norm_num) _
  calc a * (2 * (x + y)) ^ κ = a * (2 ^ κ * (x + y) ^ κ) := by rw [hsplit]
    _ ≤ a * (2 ^ κ * (2 ^ (κ - 1) * (x ^ κ + y ^ κ))) := by
        apply mul_le_mul_of_nonneg_left _ ha
        exact mul_le_mul_of_nonneg_left hconv h2κ
    _ = a * 2 ^ (2 * κ - 1) * x ^ κ + a * 2 ^ (2 * κ - 1) * y ^ κ := by
        rw [← hpow]; ring
    _ ≤ x' + y' := add_le_add h1 h2

/-- `cor:main`(b) 中两个充分条件的推导：
若 `a 2^{2κ-1} γ₁^{κ-1} δ^{κ-1} ≤ 1`，则 `a 2^{2κ-1} (γ₁δ)^κ ≤ γ₁δ`。 -/
theorem cor_main_b_delta (a κ γ₁ δ : ℝ) (_ha : 0 ≤ a) (hγ : 0 ≤ γ₁) (hδ : 0 ≤ δ)
    (hκ : 1 < κ)
    (hc : a * 2 ^ (2 * κ - 1) * γ₁ ^ (κ - 1) * δ ^ (κ - 1) ≤ 1) :
    a * 2 ^ (2 * κ - 1) * (γ₁ * δ) ^ κ ≤ γ₁ * δ := by
  have hγδ : 0 ≤ γ₁ * δ := mul_nonneg hγ hδ
  have hk : (κ - 1) + 1 ≠ 0 := by
    have : (0:ℝ) < (κ - 1) + 1 := by linarith
    exact this.ne'
  have hsplit : (γ₁ * δ) ^ κ = (γ₁ * δ) ^ (κ - 1) * (γ₁ * δ) := by
    calc (γ₁ * δ) ^ κ = (γ₁ * δ) ^ ((κ - 1) + 1) := by rw [sub_add_cancel]
      _ = (γ₁ * δ) ^ (κ - 1) * (γ₁ * δ) ^ (1:ℝ) := Real.rpow_add' hγδ hk
      _ = (γ₁ * δ) ^ (κ - 1) * (γ₁ * δ) := by rw [Real.rpow_one]
  have hm : (γ₁ * δ) ^ (κ - 1) = γ₁ ^ (κ - 1) * δ ^ (κ - 1) := Real.mul_rpow hγ hδ
  calc a * 2 ^ (2 * κ - 1) * (γ₁ * δ) ^ κ
      = (a * 2 ^ (2 * κ - 1) * γ₁ ^ (κ - 1) * δ ^ (κ - 1)) * (γ₁ * δ) := by
        rw [hsplit, hm]; ring
    _ ≤ 1 * (γ₁ * δ) := mul_le_mul_of_nonneg_right hc hγδ
    _ = γ₁ * δ := one_mul _

/-- **Corollary `cor:main`(c).** 若 `ε_N ≤ 2γ₁δ + 2γ₂ k_N^{-3/2}` 且
`k_N ≥ c̄ δ^{-2/3}`（写成 `k_N^{-3/2} ≤ c̄^{-3/2} δ`），则 `ε_N ≤ 2(γ₁ + γ₂ c̄^{-3/2}) δ`。 -/
theorem cor_main_c (εN γ₁ γ₂ δ K C : ℝ) (hγ₂ : 0 ≤ γ₂)
    (hε : εN ≤ 2 * γ₁ * δ + 2 * γ₂ * K) (hK : K ≤ C * δ) :
    εN ≤ 2 * (γ₁ + γ₂ * C) * δ := by
  have : γ₂ * K ≤ γ₂ * (C * δ) := mul_le_mul_of_nonneg_left hK hγ₂
  nlinarith

end PaperVerify.RLM
