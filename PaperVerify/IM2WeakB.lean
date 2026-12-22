import PaperVerify.IM2Interp2
import PaperVerify.IM2WeakA

/-! # integer `s ≥ 2` — interpolation for a tower with a weak `L²` top level

`D₀, …, D_{m+1}` continuous on `[0,1]`, `D_{j+1} = D_j'` on `(0,1)` for `j ≤ m`, `D_{m+2}` the weak derivative of `D_{m+1}`,
`D_{m+2} ∈ L²`, `s = m + 2`:
`‖D₁‖² ≤ C ‖D₀‖^{2(1-1/s)} (‖D₀‖² + ‖D_s‖²)^{1/s}`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.InterpFrac (opt)

theorem interp_towerW (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ → ℝ → ℝ),
      (∀ j, j ≤ m + 1 → ContinuousOn (D j) (Icc 0 1)) →
      (∀ j, j < m + 1 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) →
      WDer (D (m + 1)) (D (m + 2)) 0 1 →
      IntervalIntegrable (D (m + 2)) volume 0 1 →
      IntervalIntegrable (fun x => D (m + 2) x ^ 2) volume 0 1 →
      ∫ x in (0:ℝ)..1, D 1 x ^ 2 ≤
        C * (∫ x in (0:ℝ)..1, D 0 x ^ 2) ^ (1 - 1 / ((m:ℝ) + 2)) *
          ((∫ x in (0:ℝ)..1, D 0 x ^ 2) + ∫ x in (0:ℝ)..1, D (m + 2) x ^ 2) ^
            (1 / ((m:ℝ) + 2)) := by
  obtain ⟨K, hK, H⟩ := chain 144 144 (by norm_num) (by norm_num) m
  refine ⟨4002 * (K + 1), by positivity, fun D hc hd hw hi hi2 => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun j => ∫ x in (0:ℝ)..1, D j x ^ 2 := ⟨_, rfl⟩
  have hA0 : ∀ j, 0 ≤ A j := fun j => by
    rw [hA]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∫ x in (0:ℝ)..1, D (m + 2) x ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have base : ∀ i, i < m → ∀ N : ℕ, 0 < N →
      A (i + 1) ≤ 144 * ((N:ℝ) ^ 2 * A i + A (i + 2) / (N:ℝ) ^ 2) := fun i hi' N hN => by
    have h := order2_N (hc i (by omega)) (hc (i + 1) (by omega)) (hc (i + 2) (by omega))
      (hd i (by omega)) (hd (i + 1) (by omega)) N hN
    rw [hA]
    show ∫ x in (0:ℝ)..1, D (i + 1) x ^ 2 ≤ 144 * ((N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, D i x ^ 2) +
      (∫ x in (0:ℝ)..1, D (i + 2) x ^ 2) / (N:ℝ) ^ 2)
    have h0 : 0 ≤ (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D i x ^ 2 :=
      mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    have e : 144 / (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D (i + 2) x ^ 2 =
        144 * ((∫ x in (0:ℝ)..1, D (i + 2) x ^ 2) / (N:ℝ) ^ 2) := by ring
    rw [e] at h
    linarith
  have top : ∀ N : ℕ, 0 < N →
      A (m + 1) ≤ 144 * ((N:ℝ) ^ 2 * A m + (N:ℝ) ^ (-(2 * (1:ℝ))) * T) := fun N hN => by
    have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
    have h := order2_NW (hc m (by omega)) (hc (m + 1) le_rfl) hi hi2 (hd m (by omega))
      hw N hN
    have e2 : (N:ℝ) ^ (-(2 * (1:ℝ))) = 1 / (N:ℝ) ^ 2 := by
      rw [mul_one, show (-(2:ℝ)) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hN'.le,
        Real.rpow_natCast, one_div]
    rw [hA, hT, e2]
    show ∫ x in (0:ℝ)..1, D (m + 1) x ^ 2 ≤ 144 * ((N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, D m x ^ 2) +
      1 / (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D (m + 2) x ^ 2)
    have h0 : 0 ≤ (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D m x ^ 2 :=
      mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    have e : 144 / (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D (m + 2) x ^ 2 =
        144 * (1 / (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D (m + 2) x ^ 2) := by ring
    rw [e] at h
    linarith
  have hfin := H A T 1 m hA0 hT0 base top 0 (by omega)
  -- optimisation
  have hopt := opt (X := A 1) (A := (K + 1) * A 0) (B := (K + 1) * T)
    (p := 2 * (1 + (m:ℝ))) (by positivity) (mul_nonneg (by linarith) (hA0 0))
    (mul_nonneg (by linarith) hT0) (fun N hN => by
      have h := hfin N hN
      have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
      have p1 : 0 ≤ (N:ℝ) ^ 2 * A 0 := mul_nonneg (sq_nonneg _) (hA0 0)
      have p2 : 0 ≤ (N:ℝ) ^ (-(2 * (1 + (m:ℝ)))) * T :=
        mul_nonneg (Real.rpow_nonneg hN'.le _) hT0
      have h1 : K * ((N:ℝ) ^ 2 * A 0 + (N:ℝ) ^ (-(2 * (1 + (m:ℝ)))) * T) ≤
          (K + 1) * ((N:ℝ) ^ 2 * A 0 + (N:ℝ) ^ (-(2 * (1 + (m:ℝ)))) * T) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (K + 1) * ((N:ℝ) ^ 2 * A 0 + (N:ℝ) ^ (-(2 * (1 + (m:ℝ)))) * T) ≤
          800 * (N:ℝ) ^ 2 * ((K + 1) * A 0) +
            802 * (N:ℝ) ^ (-(2 * (1 + (m:ℝ)))) * ((K + 1) * T) := by
        have q1 : 0 ≤ (K + 1) * ((N:ℝ) ^ 2 * A 0) := mul_nonneg (by linarith) p1
        have q2 : 0 ≤ (K + 1) * ((N:ℝ) ^ (-(2 * (1 + (m:ℝ)))) * T) := mul_nonneg (by linarith) p2
        nlinarith
      exact (h.trans h1).trans h2)
  have e : 2 / (2 * (1 + (m:ℝ)) + 2) = 1 / ((m:ℝ) + 2) := by
    have : (m:ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hopt
  have hθ0 : 0 ≤ 1 / ((m:ℝ) + 2) := by positivity
  have hθ1 : 1 / ((m:ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hK1 : 0 ≤ K + 1 := by linarith
  have r1 : ((K + 1) * A 0) ^ (1 - 1 / ((m:ℝ) + 2)) =
      (K + 1) ^ (1 - 1 / ((m:ℝ) + 2)) * A 0 ^ (1 - 1 / ((m:ℝ) + 2)) :=
    Real.mul_rpow hK1 (hA0 0)
  have r2 : ((K + 1) * A 0 + (K + 1) * T) ^ (1 / ((m:ℝ) + 2)) =
      (K + 1) ^ (1 / ((m:ℝ) + 2)) * (A 0 + T) ^ (1 / ((m:ℝ) + 2)) := by
    rw [← mul_add]; exact Real.mul_rpow hK1 (add_nonneg (hA0 0) hT0)
  have r3 : (K + 1) ^ (1 - 1 / ((m:ℝ) + 2)) * (K + 1) ^ (1 / ((m:ℝ) + 2)) = K + 1 := by
    rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
  rw [r1, r2] at hopt
  have hfinal : A 1 ≤ 4002 * (K + 1) * A 0 ^ (1 - 1 / ((m:ℝ) + 2)) *
      (A 0 + T) ^ (1 / ((m:ℝ) + 2)) := by
    refine hopt.trans (le_of_eq ?_)
    calc 4002 * ((K + 1) ^ (1 - 1 / ((m:ℝ) + 2)) * A 0 ^ (1 - 1 / ((m:ℝ) + 2))) *
          ((K + 1) ^ (1 / ((m:ℝ) + 2)) * (A 0 + T) ^ (1 / ((m:ℝ) + 2)))
        = 4002 * ((K + 1) ^ (1 - 1 / ((m:ℝ) + 2)) * (K + 1) ^ (1 / ((m:ℝ) + 2))) *
            A 0 ^ (1 - 1 / ((m:ℝ) + 2)) * (A 0 + T) ^ (1 / ((m:ℝ) + 2)) := by ring
      _ = _ := by rw [r3]
  rw [hA, hT] at hfinal
  exact hfinal

end PaperVerify.IM2

#print axioms PaperVerify.IM2.interp_towerW
