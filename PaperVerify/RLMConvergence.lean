/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem

  本文件形式化第 3 节「收敛框架」中与具体 PDE 无关的部分：
    * Lemma `lem:same`   （误差递推 ε_{j+1} ≤ a ε_j^κ + b 的有界性与衰减）
    * Theorem `thm:main` 的归纳骨架（在 Lemma `lem:step` 给出的单步不等式之上）

  Lemma `lem:step` 本身以及 (A1)(A2) 两个估计（Theorem `thm:ls`、Corollary `cor:rem`）
  依赖 Sobolev 空间和散射理论，这里作为假设 `he_rec`、`hε_rec` 输入。

  形式化时发现论文里没写出来的隐含假设（见下方 `same` 的假设列表）：
    * a ≥ 0、κ > 1：在框架段落里给了，但没写在 Lemma `lem:same` 的叙述里；
    * ε_j ≥ 0：误差是范数，自然成立；
    * b ≥ 0：j = 0 时结论 ε_0 ≤ ε_0 + (4/3) b 需要它。论文中 b = 2C_sη + 2βM ≥ 0，
      所以没有问题，只是建议在引理叙述里补上。

  状态：已用 Lean 4 + Mathlib 编译通过，无 sorry；`#print axioms` 只显示
        propext、Classical.choice、Quot.sound 三条标准公理。
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

namespace PaperVerify.RLM

/-- 关键收缩：若 `0 ≤ x ≤ r` 且 `a r^(κ-1) ≤ 1/4`，则 `a x^κ ≤ x/4`。 -/
lemma contraction {a κ r x : ℝ} (ha : 0 ≤ a) (hκ : 1 < κ)
    (hx0 : 0 ≤ x) (hxr : x ≤ r) (hr : a * r ^ (κ - 1) ≤ 1 / 4) :
    a * x ^ κ ≤ x / 4 := by
  have hsplit : x ^ κ = x ^ (κ - 1) * x := by
    have h : (κ - 1) + 1 ≠ 0 := by
      have : (0:ℝ) < (κ - 1) + 1 := by linarith
      exact this.ne'
    calc x ^ κ = x ^ ((κ - 1) + 1) := by rw [sub_add_cancel]
      _ = x ^ (κ - 1) * x ^ (1:ℝ) := Real.rpow_add' hx0 h
      _ = x ^ (κ - 1) * x := by rw [Real.rpow_one]
  have hmono : x ^ (κ - 1) ≤ r ^ (κ - 1) :=
    Real.rpow_le_rpow hx0 hxr (by linarith)
  calc a * x ^ κ = (a * x ^ (κ - 1)) * x := by rw [hsplit]; ring
    _ ≤ (a * r ^ (κ - 1)) * x := by
        apply mul_le_mul_of_nonneg_right _ hx0
        exact mul_le_mul_of_nonneg_left hmono ha
    _ ≤ (1 / 4) * x := mul_le_mul_of_nonneg_right hr hx0
    _ = x / 4 := by ring

/-- 论文中 `r = (4a)^{-1/(κ-1)}` 恰好满足 `a r^(κ-1) = 1/4`。 -/
lemma r_explicit {a κ : ℝ} (ha : 0 < a) (hκ : 1 < κ) :
    a * ((4 * a) ^ (-1 / (κ - 1))) ^ (κ - 1) = 1 / 4 := by
  have h4a : 0 ≤ 4 * a := by linarith
  have hk : κ - 1 ≠ 0 := (sub_pos.mpr hκ).ne'
  rw [← Real.rpow_mul h4a]
  have hexp : -1 / (κ - 1) * (κ - 1) = -1 := by field_simp
  rw [hexp, Real.rpow_neg_one]
  calc a * (4 * a)⁻¹ = (a * a⁻¹) * 4⁻¹ := by rw [mul_inv]; ring
    _ = 1 / 4 := by rw [mul_inv_cancel₀ ha.ne']; norm_num

/-- **Lemma `lem:same`.**
设 `ε_{j+1} ≤ a ε_j^κ + b`，`a r^(κ-1) ≤ 1/4`（例如 `r = (4a)^{-1/(κ-1)}`），
`ε_0 ≤ r`，`0 ≤ b ≤ (3/4) r`。则对所有 `j`：
`ε_j ≤ r` 且 `ε_j ≤ 4^{-j} ε_0 + (4/3) b`。 -/
theorem same (a b κ r : ℝ) (ε : ℕ → ℝ)
    (ha : 0 ≤ a) (hκ : 1 < κ) (hr : a * r ^ (κ - 1) ≤ 1 / 4)
    (hε : ∀ j, 0 ≤ ε j) (hrec : ∀ j, ε (j + 1) ≤ a * ε j ^ κ + b)
    (h0 : ε 0 ≤ r) (hb : b ≤ 3 / 4 * r) (hb0 : 0 ≤ b) :
    ∀ j, ε j ≤ r ∧ ε j ≤ (1 / 4 : ℝ) ^ j * ε 0 + 4 / 3 * b := by
  intro j
  induction j with
  | zero =>
    refine ⟨h0, ?_⟩
    have h1 : (1 / 4 : ℝ) ^ 0 * ε 0 = ε 0 := by ring
    linarith
  | succ j ih =>
    obtain ⟨ihr, ihb⟩ := ih
    have hc := contraction ha hκ (hε j) ihr hr
    have hstep : ε (j + 1) ≤ ε j / 4 + b := by linarith [hrec j]
    refine ⟨by linarith, ?_⟩
    calc ε (j + 1) ≤ ε j / 4 + b := hstep
      _ ≤ ((1 / 4 : ℝ) ^ j * ε 0 + 4 / 3 * b) / 4 + b := by linarith
      _ = (1 / 4 : ℝ) ^ (j + 1) * ε 0 + 4 / 3 * b := by ring

/-- `lem:same` 用论文里的显式半径 `r = (4a)^{-1/(κ-1)}` 叙述（需要 `a > 0`）。 -/
theorem same_explicit (a b κ : ℝ) (ε : ℕ → ℝ)
    (ha : 0 < a) (hκ : 1 < κ)
    (hε : ∀ j, 0 ≤ ε j) (hrec : ∀ j, ε (j + 1) ≤ a * ε j ^ κ + b)
    (h0 : ε 0 ≤ (4 * a) ^ (-1 / (κ - 1)))
    (hb : b ≤ 3 / 4 * (4 * a) ^ (-1 / (κ - 1))) (hb0 : 0 ≤ b) :
    ∀ j, ε j ≤ (4 * a) ^ (-1 / (κ - 1)) ∧
      ε j ≤ (1 / 4 : ℝ) ^ j * ε 0 + 4 / 3 * b :=
  same a b κ _ ε ha.le hκ (le_of_eq (r_explicit ha hκ)) hε hrec h0 hb hb0

/-- **Theorem `thm:main` 的归纳骨架。**

* `e j`：第 0 层（频率 k₀）上第 j 次更新后的误差，共做 `J₀` 次；
* `ε n`：第 n 层结束时的误差，`ε 0 = e J₀`；
* `he_rec`、`hε_rec`：Lemma `lem:step` 给出的单步不等式（这里作为假设）；
* `hF0`、`hF1`：论文的条件 (F0)、(F1)；
* `hJ`：`4^{-J₀} r ≤ (2/3) b₀`，与论文的 `J₀ ≥ log₄(3r/(2b₀))` 等价。

结论：对 `n = 0, …, N`，`ε n ≤ 2 b n`。 -/
theorem rlm_main (a κ r : ℝ) (b : ℕ → ℝ) (N J₀ : ℕ) (e ε : ℕ → ℝ)
    (ha : 0 ≤ a) (hκ : 1 < κ) (hr : a * r ^ (κ - 1) ≤ 1 / 4)
    (hb : ∀ n, 0 ≤ b n)
    (he : ∀ j, 0 ≤ e j) (hε : ∀ n, 0 ≤ ε n)
    (he_rec : ∀ j, e (j + 1) ≤ a * e j ^ κ + b 0)
    (he0 : e 0 ≤ r) (hε0 : ε 0 = e J₀)
    (hε_rec : ∀ n, n < N → ε (n + 1) ≤ a * ε n ^ κ + b (n + 1))
    (hF0 : b 0 ≤ 3 / 4 * r)
    (hF1 : ∀ n, n < N → a * (2 * b n) ^ κ ≤ b (n + 1))
    (hJ : (1 / 4 : ℝ) ^ J₀ * r ≤ 2 / 3 * b 0) :
    ∀ n, n ≤ N → ε n ≤ 2 * b n := by
  intro n
  induction n with
  | zero =>
    intro _
    have hs := (same a (b 0) κ r e ha hκ hr he he_rec he0 hF0 (hb 0) J₀).2
    have hp : 0 ≤ (1 / 4 : ℝ) ^ J₀ := pow_nonneg (by norm_num) _
    have h1 : (1 / 4 : ℝ) ^ J₀ * e 0 ≤ (1 / 4 : ℝ) ^ J₀ * r :=
      mul_le_mul_of_nonneg_left he0 hp
    linarith [hε0]
  | succ n ih =>
    intro hn
    have hlt : n < N := Nat.lt_of_succ_le hn
    have ihn : ε n ≤ 2 * b n := ih (le_of_lt hlt)
    have hpow : ε n ^ κ ≤ (2 * b n) ^ κ :=
      Real.rpow_le_rpow (hε n) ihn (by linarith)
    have hmul : a * ε n ^ κ ≤ a * (2 * b n) ^ κ :=
      mul_le_mul_of_nonneg_left hpow ha
    have h1 := hε_rec n hlt
    have h2 := hF1 n hlt
    linarith

end PaperVerify.RLM
