/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem
  Lemma `lem:tail` 的两次分部积分（与 PDE 无关的部分）：
  设 𝓔' = 2κ p 𝓔，p ≠ 0，ς = (h/p)'，τ = (ς/p)'，且 h(0)=h(1)=ς(0)=ς(1)=0，则
      (2κ)² ∫₀¹ h 𝓔 = ∫₀¹ τ 𝓔，
  从而 |∫ h 𝓔| ≤ sup|τ|·sup|𝓔| / (4|κ|²)，即论文中的 O(k⁻²) 估计。
-/
import PaperVerify.RLMIdent

open MeasureTheory Set intervalIntegral

namespace PaperVerify.RLM

variable {κ : ℂ} {p E : ℝ → ℂ}

/-- 一次分部积分：`f(0) = f(1) = 0` ⇒ `2κ ∫ f p 𝓔 = -∫ f' 𝓔`。 -/
lemma ibp_once {f f' : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hE : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt E (2 * κ * p x * E x) x)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (f' x) x) (hf'c : ContinuousOn f' (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    2 * κ * ∫ x in (0:ℝ)..1, f x * p x * E x = -∫ x in (0:ℝ)..1, f' x * E x := by
  have hEc := contOn_of_deriv hE
  have hfc := contOn_of_deriv hf
  have hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => f x * E x)
      (f' x * E x + 2 * κ * (f x * p x * E x)) x := fun x hx =>
    ((hf x hx).mul (hE x hx)).congr_deriv (by ring)
  have hI1 : IntervalIntegrable (fun x => f' x * E x) volume 0 1 :=
    (hf'c.mul hEc).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun x => 2 * κ * (f x * p x * E x)) volume 0 1 :=
    (continuousOn_const.mul ((hfc.mul hp).mul hEc)).intervalIntegrable_of_Icc zero_le_one
  have := ftc01 hd ((hf'c.mul hEc).add (continuousOn_const.mul ((hfc.mul hp).mul hEc)))
  rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul, hf0, hf1] at this
  linear_combination -this

/-- **lem:tail（两次分部积分）**：`(2κ)² ∫ h 𝓔 = ∫ τ 𝓔`。 -/
theorem tail_ibp {h σ τ : ℝ → ℂ} (hpd : ∀ x ∈ Icc (0:ℝ) 1, p x ≠ 0) (hp : ContinuousOn p (Icc 0 1))
    (hE : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt E (2 * κ * p x * E x) x)
    (hσ : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => h x / p x) (σ x) x)
    (hτ : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => σ x / p x) (τ x) x)
    (hτc : ContinuousOn τ (Icc 0 1))
    (hh0 : h 0 = 0) (hh1 : h 1 = 0) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 0) :
    (2 * κ) ^ 2 * ∫ x in (0:ℝ)..1, h x * E x = ∫ x in (0:ℝ)..1, τ x * E x := by
  have hσc : ContinuousOn σ (Icc 0 1) := by
    have hc := contOn_of_deriv hτ
    refine (hc.mul hp).congr (fun x hx => ?_)
    exact (div_mul_cancel₀ (σ x) (hpd x hx)).symm
  have hσc' : ContinuousOn σ (Icc 0 1) := hσc
  have h1 := ibp_once (f := fun x => h x / p x) hp hE hσ hσc (by simp [hh0]) (by simp [hh1])
  have h2 := ibp_once (f := fun x => σ x / p x) hp hE hτ hτc (by simp [hσ0]) (by simp [hσ1])
  have e1 : ∫ x in (0:ℝ)..1, h x / p x * p x * E x = ∫ x in (0:ℝ)..1, h x * E x :=
    intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      rw [div_mul_cancel₀ _ (hpd x hx)])
  have e2 : ∫ x in (0:ℝ)..1, σ x / p x * p x * E x = ∫ x in (0:ℝ)..1, σ x * E x :=
    intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      rw [div_mul_cancel₀ _ (hpd x hx)])
  rw [e1] at h1; rw [e2] at h2
  have : (2 * κ) ^ 2 * ∫ x in (0:ℝ)..1, h x * E x = -(2 * κ) * ∫ x in (0:ℝ)..1, σ x * E x := by
    rw [pow_two, mul_assoc, h1]; ring
  rw [this, neg_mul, h2, neg_neg]


/-- **prop:pw (eq:Ribp)**：`u(1) = 0`，`𝓔(0) = 1`，p ≠ 0 ⇒
  `κ ∫₀¹ u² 𝓔 = -u(0)²/(2p(0)) - ½ ∫₀¹ (u²/p)' 𝓔`。 -/
theorem Ribp {u q : ℝ → ℂ} (hpd : ∀ x ∈ Icc (0:ℝ) 1, p x ≠ 0) (hp : ContinuousOn p (Icc 0 1))
    (hE : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt E (2 * κ * p x * E x) x) (hE0 : E 0 = 1)
    (hq : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => u x ^ 2 / p x) (q x) x)
    (hqc : ContinuousOn q (Icc 0 1)) (hu1 : u 1 = 0) :
    κ * ∫ x in (0:ℝ)..1, u x ^ 2 * E x
      = -(u 0 ^ 2 / (2 * p 0)) - (1/2) * ∫ x in (0:ℝ)..1, q x * E x := by
  have hEc := contOn_of_deriv hE
  have hfc := contOn_of_deriv hq
  have hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => u x ^ 2 / p x * E x)
      (q x * E x + 2 * κ * (u x ^ 2 / p x * p x * E x)) x := fun x hx =>
    ((hq x hx).mul (hE x hx)).congr_deriv (by ring)
  have hI1 : IntervalIntegrable (fun x => q x * E x) volume 0 1 :=
    (hqc.mul hEc).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun x => 2 * κ * (u x ^ 2 / p x * p x * E x)) volume 0 1 :=
    (continuousOn_const.mul ((hfc.mul hp).mul hEc)).intervalIntegrable_of_Icc zero_le_one
  have := ftc01 hd ((hqc.mul hEc).add (continuousOn_const.mul ((hfc.mul hp).mul hEc)))
  rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul, hu1, hE0] at this
  have e : ∫ x in (0:ℝ)..1, u x ^ 2 / p x * p x * E x = ∫ x in (0:ℝ)..1, u x ^ 2 * E x :=
    intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      rw [div_mul_cancel₀ _ (hpd x hx)])
  rw [e] at this
  have hp0 : p 0 ≠ 0 := hpd 0 ⟨le_rfl, zero_le_one⟩
  field_simp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
    mul_one] at this
  have hinv : p 0 * (p 0)⁻¹ = 1 := mul_inv_cancel₀ hp0
  linear_combination (-p 0) * this - u 0 ^ 2 * hinv


/-- **thm:rem Step 2 / prop:pw 的分解**：`∂_tΦ = κPΦ`，`Φ(x) = 1`，`h(1) = 0` ⇒
  `-κ ∫_x^1 h Φ = h(x)/P(x) + ∫_x^1 (h/P)' Φ`。 -/
theorem u_decomp {κ : ℂ} {P Φ h q : ℝ → ℂ} {x : ℝ} (hx : x ≤ 1)
    (hP0 : ∀ t ∈ Icc x 1, P t ≠ 0) (hPc : ContinuousOn P (Icc x 1))
    (hΦ : ∀ t ∈ Icc x 1, HasDerivAt Φ (κ * P t * Φ t) t) (hΦx : Φ x = 1)
    (hq : ∀ t ∈ Icc x 1, HasDerivAt (fun t => h t / P t) (q t) t)
    (hqc : ContinuousOn q (Icc x 1)) (hh1 : h 1 = 0) :
    -κ * ∫ t in x..1, h t * Φ t = h x / P x + ∫ t in x..1, q t * Φ t := by
  have hΦc : ContinuousOn Φ (Icc x 1) := fun t ht => (hΦ t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun t => h t / P t) (Icc x 1) :=
    fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ uIcc x 1, HasDerivAt (fun t => h t / P t * Φ t)
      (q t * Φ t + κ * (h t / P t * P t * Φ t)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact ((hq t ht).mul (hΦ t ht)).congr_deriv (by ring)
  have hI1 : IntervalIntegrable (fun t => q t * Φ t) volume x 1 :=
    (hqc.mul hΦc).intervalIntegrable_of_Icc hx
  have hI2 : IntervalIntegrable (fun t => κ * (h t / P t * P t * Φ t)) volume x 1 :=
    (continuousOn_const.mul ((hfc.mul hPc).mul hΦc)).intervalIntegrable_of_Icc hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul] at hftc
  have e : ∫ t in x..1, h t / P t * P t * Φ t = ∫ t in x..1, h t * Φ t :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le hx] at ht
      show h t / P t * P t * Φ t = h t * Φ t
      rw [div_mul_cancel₀ _ (hP0 t ht)])
  rw [e, hh1, hΦx, zero_div, zero_mul, mul_one, zero_sub] at hftc
  linear_combination -hftc

end PaperVerify.RLM
