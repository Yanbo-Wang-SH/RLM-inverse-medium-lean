import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # thm:sharp — the absorption step

The last step of the proof of thm:sharp, as a statement about real numbers.  With `x = ‖h‖₂`,
`Y = ‖D‖_{Y_K}`, `H1 = ‖h‖_{H¹}` (up to a constant put into `b`), `Hs = ‖h‖_{H^s}`:
from the tail bound `x ≤ A (Y + a K^{-1/2} x + b K^{-1} H1)`, the interpolation inequality
`H1 ≤ x^{1-1/s} Hs^{1/s}` and `x ≤ Hs`, one gets `x ≤ Cs Y + Cβ K^{-s} Hs` for all `K ≥ 1`,
with `Cs`, `Cβ` depending only on `s, A, a, b`. -/

namespace PaperVerify.IM2

/-- Young's inequality with exponents `s/(s-1)` and `s`, in the form used for absorption. -/
lemma young_absorb {s : ℝ} (hs : 1 < s) {c x H : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hH : 0 ≤ H) :
    c * (x ^ (1 - s⁻¹) * H ^ s⁻¹) ≤ x / 4 + c ^ s * (4:ℝ) ^ (s - 1) * H := by
  have hs0 : 0 < s := by linarith
  have hw2 : 0 ≤ s⁻¹ := (inv_pos.2 hs0).le
  have hle : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs.le
  have hw1 : 0 ≤ 1 - s⁻¹ := by linarith
  have h4 : (0:ℝ) < 4 := by norm_num
  have hcs : 0 ≤ c ^ s := Real.rpow_nonneg hc s
  have h4s : 0 < (4:ℝ) ^ (s - 1) := Real.rpow_pos_of_pos h4 _
  have hB : 0 ≤ c ^ s * (4:ℝ) ^ (s - 1) * H := mul_nonneg (mul_nonneg hcs h4s.le) hH
  have key := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (show 0 ≤ x / 4 by positivity)
    hB (by ring)
  have e1 : (x / 4) ^ (1 - s⁻¹) = x ^ (1 - s⁻¹) / (4:ℝ) ^ (1 - s⁻¹) := Real.div_rpow hx h4.le _
  have hexp : (s - 1) * s⁻¹ = 1 - s⁻¹ := by field_simp
  have e2 : (c ^ s * (4:ℝ) ^ (s - 1) * H) ^ s⁻¹ = c * (4:ℝ) ^ (1 - s⁻¹) * H ^ s⁻¹ := by
    rw [Real.mul_rpow (mul_nonneg hcs h4s.le) hH, Real.mul_rpow hcs h4s.le,
      Real.rpow_rpow_inv hc hs0.ne', ← Real.rpow_mul h4.le, hexp]
  have h4ne : (4:ℝ) ^ (1 - s⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  have e3 : (x / 4) ^ (1 - s⁻¹) * (c ^ s * (4:ℝ) ^ (s - 1) * H) ^ s⁻¹ =
      c * (x ^ (1 - s⁻¹) * H ^ s⁻¹) := by
    rw [e1, e2, div_mul_eq_mul_div, div_eq_iff h4ne]; ring
  rw [e3] at key
  have h1 : (1 - s⁻¹) * (x / 4) ≤ x / 4 :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h2 : s⁻¹ * (c ^ s * (4:ℝ) ^ (s - 1) * H) ≤ c ^ s * (4:ℝ) ^ (s - 1) * H :=
    mul_le_of_le_one_left hB hle
  linarith

/-- **thm:sharp, absorption step.** -/
theorem sharp_absorb {s : ℝ} (hs : 1 < s) {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ x Y H1 Hs K : ℝ, 0 ≤ x → 0 ≤ Y → x ≤ Hs → 1 ≤ K →
      H1 ≤ x ^ (1 - s⁻¹) * Hs ^ s⁻¹ →
      x ≤ A * (Y + a * K ^ (-(1/2:ℝ)) * x + b * K ^ (-(1:ℝ)) * H1) →
      x ≤ Cs * Y + Cβ * K ^ (-s) * Hs := by
  obtain ⟨K0, hK01, hK0sq⟩ : ∃ K0 : ℝ, 1 ≤ K0 ∧ (4 * A * a) ^ 2 ≤ K0 :=
    ⟨max 1 ((4 * A * a) ^ 2), le_max_left _ _, le_max_right _ _⟩
  have hK0pos : 0 < K0 := lt_of_lt_of_le one_pos hK01
  have hs0 : 0 < s := by linarith
  have hE0 : 0 ≤ (A * b) ^ s * (4:ℝ) ^ (s - 1) :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg hA hb) s) (Real.rpow_nonneg (by norm_num) _)
  have hK0s : 0 ≤ K0 ^ s := Real.rpow_nonneg hK0pos.le s
  refine ⟨2 * A, 2 * ((A * b) ^ s * (4:ℝ) ^ (s - 1)) + K0 ^ s, by positivity, by positivity, ?_⟩
  intro x Y H1 Hs K hx hY hxH hK hint hmain
  have hKpos : 0 < K := by linarith
  have hHs : 0 ≤ Hs := hx.trans hxH
  have hKs : 0 < K ^ (-s) := Real.rpow_pos_of_pos hKpos _
  have hT1 : 0 ≤ 2 * A * Y := by positivity
  have hT2 : 0 ≤ (A * b) ^ s * (4:ℝ) ^ (s - 1) * K ^ (-s) * Hs :=
    mul_nonneg (mul_nonneg hE0 hKs.le) hHs
  have hT3 : 0 ≤ K0 ^ s * K ^ (-s) * Hs := mul_nonneg (mul_nonneg hK0s hKs.le) hHs
  by_cases hKK : K0 ≤ K
  · have hsq : 4 * A * a ≤ K ^ (1/2:ℝ) := by
      have h1 : (4 * A * a) ^ 2 ≤ K := hK0sq.trans hKK
      have h2 : 0 ≤ 4 * A * a := by positivity
      calc 4 * A * a = ((4 * A * a) ^ 2) ^ (1/2:ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq h2]
        _ ≤ K ^ (1/2:ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hKh : 0 < K ^ (1/2:ℝ) := Real.rpow_pos_of_pos hKpos _
    have hneg : K ^ (-(1/2:ℝ)) = (K ^ (1/2:ℝ))⁻¹ := Real.rpow_neg hKpos.le _
    have hA1 : A * (a * K ^ (-(1/2:ℝ)) * x) ≤ x / 4 := by
      rw [hneg]
      have h3 : A * a * (K ^ (1/2:ℝ))⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hKh]; linarith
      calc A * (a * (K ^ (1/2:ℝ))⁻¹ * x) = A * a * (K ^ (1/2:ℝ))⁻¹ * x := by ring
        _ ≤ 1 / 4 * x := mul_le_mul_of_nonneg_right h3 hx
        _ = x / 4 := by ring
    have hneg1 : K ^ (-(1:ℝ)) = K⁻¹ := by rw [Real.rpow_neg hKpos.le, Real.rpow_one]
    have hKi : 0 < K⁻¹ := inv_pos.2 hKpos
    have hA2 : A * (b * K ^ (-(1:ℝ)) * H1) ≤
        x / 4 + (A * b) ^ s * (4:ℝ) ^ (s - 1) * K ^ (-s) * Hs := by
      have hc : 0 ≤ A * b * K⁻¹ := by positivity
      have hy := young_absorb hs hc hx hHs
      have e : (A * b * K⁻¹) ^ s = (A * b) ^ s * K ^ (-s) := by
        rw [Real.mul_rpow (mul_nonneg hA hb) hKi.le, Real.inv_rpow hKpos.le,
          ← Real.rpow_neg hKpos.le]
      rw [e] at hy
      rw [hneg1]
      calc A * (b * K⁻¹ * H1) = A * b * K⁻¹ * H1 := by ring
        _ ≤ A * b * K⁻¹ * (x ^ (1 - s⁻¹) * Hs ^ s⁻¹) := mul_le_mul_of_nonneg_left hint hc
        _ ≤ _ := by linarith
    have hmain' : x ≤ A * Y + A * (a * K ^ (-(1/2:ℝ)) * x) + A * (b * K ^ (-(1:ℝ)) * H1) := by
      calc x ≤ _ := hmain
        _ = _ := by ring
    linarith
  · have h1 : 1 ≤ K0 ^ s * K ^ (-s) := by
      rw [Real.rpow_neg hKpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hKpos s),
        one_mul]
      exact Real.rpow_le_rpow hKpos.le (not_le.1 hKK).le hs0.le
    have h2 : Hs ≤ K0 ^ s * K ^ (-s) * Hs := le_mul_of_one_le_left hHs h1
    linarith

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma sqrt_rpow {Z : ℝ} (hZ : 0 ≤ Z) (p : ℝ) : Real.sqrt (Z ^ p) = Real.sqrt Z ^ p := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ, ← Real.rpow_mul hZ, mul_comm]

/-- **thm:sharp, absorption step**, starting from the squared inequality
`X ≤ C₁ Y² + (C₂/K) X + (C₃/K²) W` with `W ≤ c₄ X^{1-1/s} N^{1/s}` (`X = ‖h‖₂²`, `W = ‖h‖²_{H¹}`,
`N = ‖h‖²_{H^s}`): `‖h‖₂ ≤ Cs Y + Cβ K^{-s} ‖h‖_{H^s}`. -/
theorem sharp_absorb_sq {s : ℝ} (hs : 1 < s) {C1 C2 C3 c4 : ℝ} (h1 : 0 ≤ C1) (h2 : 0 ≤ C2)
    (h3 : 0 ≤ C3) (h4 : 0 ≤ c4) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ X Y2 W N K : ℝ, 0 ≤ X → 0 ≤ Y2 → 0 ≤ W → X ≤ N → 1 ≤ K →
      W ≤ c4 * (X ^ (1 - s⁻¹) * N ^ s⁻¹) →
      X ≤ C1 * Y2 + C2 / K * X + C3 / K ^ 2 * W →
      Real.sqrt X ≤ Cs * Real.sqrt Y2 + Cβ * K ^ (-s) * Real.sqrt N := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := sharp_absorb hs (A := 1) (a := Real.sqrt C2)
    (b := Real.sqrt C3 * Real.sqrt c4) zero_le_one (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨Cs * Real.sqrt C1, Cβ, mul_nonneg hCs (Real.sqrt_nonneg _), hCβ, ?_⟩
  intro X Y2 W N K hX hY hW hXN hK hint hmain
  have hK0 : 0 < K := by linarith
  have hN : 0 ≤ N := hX.trans hXN
  have p1 : 0 ≤ C1 * Y2 := mul_nonneg h1 hY
  have p2 : 0 ≤ C2 / K * X := mul_nonneg (div_nonneg h2 hK0.le) hX
  have p3 : 0 ≤ C3 / K ^ 2 * W := mul_nonneg (div_nonneg h3 (by positivity)) hW
  have e0 : Real.sqrt (C1 * Y2) = Real.sqrt C1 * Real.sqrt Y2 := Real.sqrt_mul h1 _
  have e1 : Real.sqrt (C2 / K * X) = Real.sqrt C2 * K ^ (-(1/2:ℝ)) * Real.sqrt X := by
    rw [Real.sqrt_mul (div_nonneg h2 hK0.le), Real.sqrt_div h2, Real.rpow_neg hK0.le,
      ← Real.sqrt_eq_rpow]
    ring
  have hW' : Real.sqrt W ≤
      Real.sqrt c4 * (Real.sqrt X ^ (1 - s⁻¹) * Real.sqrt N ^ s⁻¹) := by
    calc Real.sqrt W ≤ Real.sqrt (c4 * (X ^ (1 - s⁻¹) * N ^ s⁻¹)) := Real.sqrt_le_sqrt hint
      _ = _ := by
          rw [Real.sqrt_mul h4, Real.sqrt_mul (Real.rpow_nonneg hX _), sqrt_rpow hX, sqrt_rpow hN]
  have e2 : Real.sqrt (C3 / K ^ 2 * W) ≤ Real.sqrt C3 * Real.sqrt c4 * K ^ (-(1:ℝ)) *
      (Real.sqrt X ^ (1 - s⁻¹) * Real.sqrt N ^ s⁻¹) := by
    rw [Real.sqrt_mul (div_nonneg h3 (by positivity)), Real.sqrt_div h3, Real.sqrt_sq hK0.le,
      Real.rpow_neg hK0.le, Real.rpow_one]
    calc Real.sqrt C3 / K * Real.sqrt W ≤ Real.sqrt C3 / K *
          (Real.sqrt c4 * (Real.sqrt X ^ (1 - s⁻¹) * Real.sqrt N ^ s⁻¹)) :=
          mul_le_mul_of_nonneg_left hW' (div_nonneg (Real.sqrt_nonneg _) hK0.le)
      _ = _ := by ring
  have hx : Real.sqrt X ≤ 1 * (Real.sqrt C1 * Real.sqrt Y2 +
      Real.sqrt C2 * K ^ (-(1/2:ℝ)) * Real.sqrt X +
      Real.sqrt C3 * Real.sqrt c4 * K ^ (-(1:ℝ)) *
        (Real.sqrt X ^ (1 - s⁻¹) * Real.sqrt N ^ s⁻¹)) := by
    rw [one_mul]
    calc Real.sqrt X ≤ Real.sqrt (C1 * Y2 + C2 / K * X + C3 / K ^ 2 * W) :=
          Real.sqrt_le_sqrt hmain
      _ ≤ Real.sqrt (C1 * Y2) + Real.sqrt (C2 / K * X) + Real.sqrt (C3 / K ^ 2 * W) :=
          (sqrt_add_le (add_nonneg p1 p2) p3).trans
            (add_le_add (sqrt_add_le p1 p2) le_rfl)
      _ ≤ _ := by rw [e0, e1]; linarith [e2]
  have hfin := H (Real.sqrt X) (Real.sqrt C1 * Real.sqrt Y2)
    (Real.sqrt X ^ (1 - s⁻¹) * Real.sqrt N ^ s⁻¹) (Real.sqrt N) K (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt hXN) hK le_rfl hx
  calc Real.sqrt X ≤ Cs * (Real.sqrt C1 * Real.sqrt Y2) + Cβ * K ^ (-s) * Real.sqrt N := hfin
    _ = _ := by ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.sharp_absorb
#print axioms PaperVerify.IM2.sharp_absorb_sq
