import PaperVerify.IM2Interp1

/-! # `s > 4` — interpolation for a tower of derivatives

`chain`: from the second-order estimates `A_{i+1} ≤ C₀ (N² A_i + N⁻² A_{i+2})` (`i < m`) and a top
estimate `A_{m+1} ≤ C₁ (N² A_m + N^{-2θ} T)` one gets `A₁ ≤ K (N² A₀ + N^{-2(θ+m)} T)`.

`interp_tower`: for `D₀, …, D_{p+3}` continuous on `[0,1]`, `D_{j+1} = D_j'` on `(0,1)`,
`s = p + 3 + σ`: `‖D₁‖² ≤ C ‖D₀‖^{2(1-1/s)} (‖D₀‖² + [D_{p+3}]²_σ)^{1/s}`, `C = C(p)`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.InterpFrac (Sem D3 interp_N opt)

theorem chain (C0 C1 : ℝ) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : ℕ → ℝ) (T θ : ℝ) (m : ℕ), (∀ j, 0 ≤ A j) → 0 ≤ T →
      (∀ i, i < m → ∀ N : ℕ, 0 < N → A (i + 1) ≤ C0 * ((N:ℝ) ^ 2 * A i + A (i + 2) / (N:ℝ) ^ 2)) →
      (∀ N : ℕ, 0 < N → A (m + 1) ≤ C1 * ((N:ℝ) ^ 2 * A m + (N:ℝ) ^ (-(2 * θ)) * T)) →
      ∀ i, i + d = m → ∀ N : ℕ, 0 < N →
        A (i + 1) ≤ K * ((N:ℝ) ^ 2 * A i + (N:ℝ) ^ (-(2 * (θ + d))) * T) := by
  induction d with
  | zero =>
    refine ⟨C1, hC1, fun A T θ m _ _ _ top i hi N hN => ?_⟩
    have : i = m := by omega
    subst this
    simpa using top N hN
  | succ d ih =>
    obtain ⟨K, hK, H⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈2 * C0 * K⌉₊ + 1 := ⟨_, rfl⟩
    have hk1 : (1:ℝ) ≤ k := by rw [hk]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * C0 * K⌉₊]
    have hkk : 2 * C0 * K ≤ (k:ℝ) ^ 2 := by
      have h1 : 2 * C0 * K ≤ (k:ℝ) := by
        rw [hk]; push_cast; linarith [Nat.le_ceil (2 * C0 * K)]
      nlinarith
    refine ⟨2 * C0 * (k:ℝ) ^ 2 + 1, by positivity, fun A T θ m hA hT base top i hi N hN => ?_⟩
    have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
    have hIH := H A T θ m hA hT base top (i + 1) (by omega) N hN
    have hb := base i (by omega) (k * N) (Nat.mul_pos (by omega) hN)
    push_cast at hb
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (N:ℝ) ^ 2 := ⟨_, rfl⟩
    have hP0 : 0 < P := by rw [hP]; positivity
    obtain ⟨kk, hkkd⟩ : ∃ kk : ℝ, kk = (k:ℝ) ^ 2 := ⟨_, rfl⟩
    have hkk0 : 0 < kk := by rw [hkkd]; positivity
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (N:ℝ) ^ (-(2 * (θ + d))) * T := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg (Real.rpow_nonneg hN'.le _) hT
    have eE : (N:ℝ) ^ (-(2 * (θ + ((d + 1 : ℕ) : ℝ)))) * T = E / P := by
      have h2 : (N:ℝ) ^ (-2:ℝ) = 1 / (N:ℝ) ^ 2 := by
        rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hN'.le, Real.rpow_natCast,
          one_div]
      rw [hE, hP, show -(2 * (θ + ((d + 1 : ℕ) : ℝ))) = -(2 * (θ + d)) + (-2) by push_cast; ring,
        Real.rpow_add hN', h2]
      ring
    rw [eE]
    have e1 : ((k:ℝ) * N) ^ 2 = kk * P := by rw [hkkd, hP]; ring
    rw [show i + 1 + 1 = i + 2 from rfl, ← hP, ← hE] at hIH
    rw [e1] at hb
    have ha := hA i
    have hx := hA (i + 1)
    have hz := hA (i + 2)
    generalize A i = a at hb hIH ha ⊢
    generalize A (i + 1) = x at hb hIH hx ⊢
    generalize A (i + 2) = z at hb hIH hz
    rw [← hkkd] at hkk ⊢
    have hEP : 0 ≤ E / P := div_nonneg hE0 hP0.le
    have h2 : z / (kk * P) ≤ K / kk * x + K / kk * (E / P) := by
      rw [div_le_iff₀ (by positivity)]
      have : (K / kk * x + K / kk * (E / P)) * (kk * P) = K * (P * x + E) := by field_simp
      rw [this]; exact hIH
    have h3 : C0 * (K / kk) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hkk0]; linarith
    have h4 : C0 * (z / (kk * P)) ≤ 1 / 2 * x + 1 / 2 * (E / P) := by
      have a1 := mul_le_mul_of_nonneg_left h2 hC0
      have a2 := mul_le_mul_of_nonneg_right h3 hx
      have a3 := mul_le_mul_of_nonneg_right h3 hEP
      nlinarith
    have h5 : x ≤ 2 * C0 * kk * (P * a) + E / P := by
      have : x ≤ C0 * (kk * P * a) + C0 * (z / (kk * P)) := by rw [← mul_add]; exact hb
      nlinarith
    have h6 : 0 ≤ P * a := mul_nonneg hP0.le ha
    have h7 : 0 ≤ 2 * C0 * kk := by positivity
    have h8 := mul_nonneg h7 hEP
    have e9 : (2 * C0 * kk + 1) * (P * a + E / P) =
        2 * C0 * kk * (P * a) + E / P + (2 * C0 * kk * (E / P) + P * a) := by ring
    rw [← hP, e9]; linarith

/-- interpolation for a tower of derivatives, `s = p + 3 + σ` -/
theorem interp_tower (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ → ℝ → ℝ) (σ : ℝ), 0 ≤ σ →
      (∀ j, j ≤ p + 3 → ContinuousOn (D j) (Icc 0 1)) →
      (∀ j, j < p + 3 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) →
      Sem σ (D (p + 3)) 0 1 ≠ ⊤ →
      ∫ x in (0:ℝ)..1, D 1 x ^ 2 ≤
        C * (∫ x in (0:ℝ)..1, D 0 x ^ 2) ^ (1 - 1 / ((p:ℝ) + 3 + σ)) *
          ((∫ x in (0:ℝ)..1, D 0 x ^ 2) + (Sem σ (D (p + 3)) 0 1).toReal) ^
            (1 / ((p:ℝ) + 3 + σ)) := by
  obtain ⟨K, hK, H⟩ := chain 144 802 (by norm_num) (by norm_num) p
  refine ⟨4002 * (K + 1), by positivity, fun D σ hσ hc hd hS => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun j => ∫ x in (0:ℝ)..1, D j x ^ 2 := ⟨_, rfl⟩
  have hA0 : ∀ j, 0 ≤ A j := fun j => by
    rw [hA]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (Sem σ (D (p + 3)) 0 1).toReal := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact ENNReal.toReal_nonneg
  have base : ∀ i, i < p → ∀ N : ℕ, 0 < N →
      A (i + 1) ≤ 144 * ((N:ℝ) ^ 2 * A i + A (i + 2) / (N:ℝ) ^ 2) := fun i hi N hN => by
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
      A (p + 1) ≤ 802 * ((N:ℝ) ^ 2 * A p + (N:ℝ) ^ (-(2 * (2 + σ))) * T) := fun N hN => by
    have h := interp_N ⟨D p, D (p + 1), D (p + 2), D (p + 3), hd p (by omega),
      hd (p + 1) (by omega), hd (p + 2) (by omega), hc p (by omega), hc (p + 1) (by omega),
      hc (p + 2) (by omega), hc (p + 3) le_rfl⟩ hσ hS N hN
    rw [hA, hT]
    show ∫ x in (0:ℝ)..1, D (p + 1) x ^ 2 ≤ 802 * ((N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, D p x ^ 2) +
      (N:ℝ) ^ (-(2 * (2 + σ))) * (Sem σ (D (p + 3)) 0 1).toReal)
    have h0 : 0 ≤ (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, D p x ^ 2 :=
      mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    rw [show -(2 * (2 + σ)) = -(4 + 2 * σ) by ring]
    have h' : ∫ x in (0:ℝ)..1, D (p + 1) x ^ 2 ≤ 800 * (N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, D p x ^ 2) +
        802 * (N:ℝ) ^ (-(4 + 2 * σ)) * (Sem σ (D (p + 3)) 0 1).toReal := h
    linarith
  have hfin := H A T (2 + σ) p hA0 hT0 base top 0 (by omega)
  -- optimisation
  have hopt := opt (X := A 1) (A := (K + 1) * A 0) (B := (K + 1) * T)
    (p := 2 * (2 + σ + p)) (by positivity) (mul_nonneg (by linarith) (hA0 0))
    (mul_nonneg (by linarith) hT0) (fun N hN => by
      have h := hfin N hN
      have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
      have p1 : 0 ≤ (N:ℝ) ^ 2 * A 0 := mul_nonneg (sq_nonneg _) (hA0 0)
      have p2 : 0 ≤ (N:ℝ) ^ (-(2 * (2 + σ + p))) * T :=
        mul_nonneg (Real.rpow_nonneg hN'.le _) hT0
      have h1 : K * ((N:ℝ) ^ 2 * A 0 + (N:ℝ) ^ (-(2 * (2 + σ + p))) * T) ≤
          (K + 1) * ((N:ℝ) ^ 2 * A 0 + (N:ℝ) ^ (-(2 * (2 + σ + p))) * T) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (K + 1) * ((N:ℝ) ^ 2 * A 0 + (N:ℝ) ^ (-(2 * (2 + σ + p))) * T) ≤
          800 * (N:ℝ) ^ 2 * ((K + 1) * A 0) +
            802 * (N:ℝ) ^ (-(2 * (2 + σ + p))) * ((K + 1) * T) := by
        have q1 : 0 ≤ (K + 1) * ((N:ℝ) ^ 2 * A 0) := mul_nonneg (by linarith) p1
        have q2 : 0 ≤ (K + 1) * ((N:ℝ) ^ (-(2 * (2 + σ + p))) * T) := mul_nonneg (by linarith) p2
        nlinarith
      exact (h.trans h1).trans h2)
  have e : 2 / (2 * (2 + σ + p) + 2) = 1 / ((p:ℝ) + 3 + σ) := by
    have : (p:ℝ) + 3 + σ ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hopt
  have hθ0 : 0 ≤ 1 / ((p:ℝ) + 3 + σ) := by positivity
  have hθ1 : 1 / ((p:ℝ) + 3 + σ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hK1 : 0 ≤ K + 1 := by linarith
  have r1 : ((K + 1) * A 0) ^ (1 - 1 / ((p:ℝ) + 3 + σ)) =
      (K + 1) ^ (1 - 1 / ((p:ℝ) + 3 + σ)) * A 0 ^ (1 - 1 / ((p:ℝ) + 3 + σ)) :=
    Real.mul_rpow hK1 (hA0 0)
  have r2 : ((K + 1) * A 0 + (K + 1) * T) ^ (1 / ((p:ℝ) + 3 + σ)) =
      (K + 1) ^ (1 / ((p:ℝ) + 3 + σ)) * (A 0 + T) ^ (1 / ((p:ℝ) + 3 + σ)) := by
    rw [← mul_add]; exact Real.mul_rpow hK1 (add_nonneg (hA0 0) hT0)
  have r3 : (K + 1) ^ (1 - 1 / ((p:ℝ) + 3 + σ)) * (K + 1) ^ (1 / ((p:ℝ) + 3 + σ)) = K + 1 := by
    rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
  rw [r1, r2] at hopt
  have hfinal : A 1 ≤ 4002 * (K + 1) * A 0 ^ (1 - 1 / ((p:ℝ) + 3 + σ)) *
      (A 0 + T) ^ (1 / ((p:ℝ) + 3 + σ)) := by
    refine hopt.trans (le_of_eq ?_)
    calc 4002 * ((K + 1) ^ (1 - 1 / ((p:ℝ) + 3 + σ)) * A 0 ^ (1 - 1 / ((p:ℝ) + 3 + σ))) *
          ((K + 1) ^ (1 / ((p:ℝ) + 3 + σ)) * (A 0 + T) ^ (1 / ((p:ℝ) + 3 + σ)))
        = 4002 * ((K + 1) ^ (1 - 1 / ((p:ℝ) + 3 + σ)) * (K + 1) ^ (1 / ((p:ℝ) + 3 + σ))) *
            A 0 ^ (1 - 1 / ((p:ℝ) + 3 + σ)) * (A 0 + T) ^ (1 / ((p:ℝ) + 3 + σ)) := by ring
      _ = _ := by rw [r3]
  rw [hA, hT] at hfinal
  exact hfinal

end PaperVerify.IM2

#print axioms PaperVerify.IM2.chain
#print axioms PaperVerify.IM2.interp_tower
