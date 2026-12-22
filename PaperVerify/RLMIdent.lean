/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem
  本文件形式化第 2 节的两个精确恒等式（与具体 PDE 无关的常微分部分）：
    * Lemma `lem:Rexact` (a)(c)：
        (a) w' + 2κ p w = κ h，w(1) = 0  ⇒  w(0) = -κ ∫₀¹ h 𝓔；
        (c) u' + κ P u = κ h，u(1) = 0，P = u + 2p  ⇒  u(0) - w(0) = κ ∫₀¹ u² 𝓔；
    * Lemma `lem:ident`（不含三次项的恒等式）：
        κ ∫₀¹ u² 𝓔 = u(0)²/P(0) + κ ∫₀¹ (1 - 4p²/P²) h 𝓔 - 2 ∫₀¹ u² p' 𝓔 / P²。
  这里 κ 代表论文中的 ik（任意复数均可），𝓔' = 2κ p 𝓔，𝓔(0) = 1。
  论文中 P = p̃ + p、u = p̃ - p，所以 P = u + 2p；P(x) ≠ 0 来自 Re p, Re p̃ > 0。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set intervalIntegral

namespace PaperVerify.RLM

variable {κ : ℂ} {p p' u h E w : ℝ → ℂ}

/-- FTC 的便捷形式：在 [0,1] 上可导且导数连续。 -/
lemma ftc01 {f f' : ℝ → ℂ} (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Icc 0 1)) : f 1 - f 0 = ∫ x in (0:ℝ)..1, f' x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (by
    rwa [uIcc_of_le zero_le_one] at hx))]
  exact (hc.intervalIntegrable_of_Icc zero_le_one)

lemma contOn_of_deriv {f : ℝ → ℂ} {f' : ℝ → ℂ} (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (f' x) x) :
    ContinuousOn f (Icc 0 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt

/-- **lem:Rexact (a)**。 -/
theorem Rexact_a (hp : ContinuousOn p (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (hE : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt E (2 * κ * p x * E x) x) (hE0 : E 0 = 1)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt w (κ * h x - 2 * κ * p x * w x) x) (hw1 : w 1 = 0) :
    w 0 = -κ * ∫ x in (0:ℝ)..1, h x * E x := by
  have hEc := contOn_of_deriv hE
  have hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => E x * w x) (κ * (h x * E x)) x := by
    intro x hx
    exact ((hE x hx).mul (hw x hx)).congr_deriv (by ring)
  have := ftc01 hd ((hh.mul hEc).const_smul κ |>.congr (fun x _ => by simp [smul_eq_mul]))
  rw [intervalIntegral.integral_const_mul, hw1, hE0] at this
  simp only [mul_zero, one_mul, zero_sub] at this
  linear_combination -this

/-- **lem:Rexact (c)**：`u(0) - w(0) = κ ∫₀¹ u² 𝓔`。 -/
theorem Rexact_c (hp : ContinuousOn p (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (hE : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt E (2 * κ * p x * E x) x) (hE0 : E 0 = 1)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt w (κ * h x - 2 * κ * p x * w x) x) (hw1 : w 1 = 0)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt u (κ * h x - κ * (u x + 2 * p x) * u x) x)
    (hu1 : u 1 = 0) :
    u 0 - w 0 = κ * ∫ x in (0:ℝ)..1, u x ^ 2 * E x := by
  have hEc := contOn_of_deriv hE
  have huc := contOn_of_deriv hu
  have hd : ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun x => E x * (u x - w x)) (-κ * (u x ^ 2 * E x)) x := by
    intro x hx
    exact ((hE x hx).mul ((hu x hx).sub (hw x hx))).congr_deriv (by
      simp only [Pi.sub_apply]; ring)
  have hc : ContinuousOn (fun x => -κ * (u x ^ 2 * E x)) (Icc 0 1) :=
    continuousOn_const.mul ((huc.pow 2).mul hEc)
  have := ftc01 hd hc
  rw [intervalIntegral.integral_const_mul, hw1, hu1, hE0] at this
  linear_combination -this

/-- **lem:ident**：不含三次项的精确恒等式。 -/
theorem ident (hp : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt p (p' x) x)
    (hp'c : ContinuousOn p' (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (hE : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt E (2 * κ * p x * E x) x) (hE0 : E 0 = 1)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt u (κ * h x - κ * (u x + 2 * p x) * u x) x)
    (hu1 : u 1 = 0) (hP : ∀ x ∈ Icc (0:ℝ) 1, u x + 2 * p x ≠ 0) :
    κ * ∫ x in (0:ℝ)..1, u x ^ 2 * E x
      = u 0 ^ 2 / (u 0 + 2 * p 0)
        + κ * (∫ x in (0:ℝ)..1, (1 - 4 * p x ^ 2 / (u x + 2 * p x) ^ 2) * h x * E x)
        - 2 * ∫ x in (0:ℝ)..1, u x ^ 2 * p' x * E x / (u x + 2 * p x) ^ 2 := by
  have hEc := contOn_of_deriv hE
  have huc := contOn_of_deriv hu
  have hpc := contOn_of_deriv hp
  have hPc : ContinuousOn (fun x => u x + 2 * p x) (Icc 0 1) := huc.add (continuousOn_const.mul hpc)
  have hP2 : ∀ x ∈ Icc (0:ℝ) 1, (u x + 2 * p x) ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hP x hx)
  -- f = u² 𝓔 / P
  have hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => u x ^ 2 * E x / (u x + 2 * p x))
      (-κ * (u x ^ 2 * E x) + κ * ((1 - 4 * p x ^ 2 / (u x + 2 * p x) ^ 2) * h x * E x)
        - 2 * (u x ^ 2 * p' x * E x / (u x + 2 * p x) ^ 2)) x := by
    intro x hx
    have hPx := hP x hx
    have h1 := (((hu x hx).pow 2).mul (hE x hx)).div ((hu x hx).add ((hp x hx).const_mul 2)) hPx
    refine h1.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  have hc : ContinuousOn (fun x => -κ * (u x ^ 2 * E x)
      + κ * ((1 - 4 * p x ^ 2 / (u x + 2 * p x) ^ 2) * h x * E x)
      - 2 * (u x ^ 2 * p' x * E x / (u x + 2 * p x) ^ 2)) (Icc 0 1) := by
    refine ((continuousOn_const.mul ((huc.pow 2).mul hEc)).add (continuousOn_const.mul
      (((continuousOn_const.sub ((continuousOn_const.mul (hpc.pow 2)).div (hPc.pow 2) hP2)).mul
        hh).mul hEc))).sub (continuousOn_const.mul ?_)
    exact ((((huc.pow 2).mul hp'c).mul hEc).div (hPc.pow 2) hP2)
  have hI1 : IntervalIntegrable (fun x => -κ * (u x ^ 2 * E x)) volume 0 1 :=
    (continuousOn_const.mul ((huc.pow 2).mul hEc)).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun x => κ * ((1 - 4 * p x ^ 2 / (u x + 2 * p x) ^ 2) * h x * E x))
      volume 0 1 :=
    (continuousOn_const.mul (((continuousOn_const.sub ((continuousOn_const.mul (hpc.pow 2)).div
      (hPc.pow 2) hP2)).mul hh).mul hEc)).intervalIntegrable_of_Icc zero_le_one
  have hI3 : IntervalIntegrable (fun x => 2 * (u x ^ 2 * p' x * E x / (u x + 2 * p x) ^ 2))
      volume 0 1 :=
    (continuousOn_const.mul ((((huc.pow 2).mul hp'c).mul hEc).div (hPc.pow 2) hP2)).intervalIntegrable_of_Icc
      zero_le_one
  have := ftc01 hd hc
  rw [intervalIntegral.integral_sub (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hu1, hE0] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    mul_one] at this
  linear_combination this

end PaperVerify.RLM
