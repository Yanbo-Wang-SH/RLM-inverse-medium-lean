import PaperVerify.RLMRemFinal

/-! # **thm:rem** (uniform constants)

For `q, q̃ = q + h` in the class `InZ(μ,Q)` and every band `(0,K]`,
`‖R‖²_{Y} = ∫_0^K min(1,k⁻²) |R(k)|² dk ≤ C (‖h‖²_{L²} + ‖h'‖²_{L²}) ‖h‖²_{L²}`,
i.e. `‖R‖_{Y_n} ≤ √C ‖h‖_{H¹} ‖h‖_{L²}`, with `C` depending only on `(μ, Q)`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

/-- the weight `ω(k) = min(1, k⁻²)` -/
noncomputable def omg (k : ℝ) : ℝ := min 1 (1 / k ^ 2)

lemma omg_meas : Measurable omg :=
  measurable_const.min (measurable_const.div (measurable_id.pow_const 2))

lemma omg_bounds (k : ℝ) : 0 ≤ omg k ∧ omg k ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

lemma omg_of_le_one {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) : omg k = 1 := by
  apply min_eq_left
  rw [le_div_iff₀ (by have := hk.1; positivity), one_mul]
  exact pow_le_one₀ hk.1.le hk.2

lemma omg_of_ge_one {k : ℝ} (hk : 1 ≤ k) : omg k = 1 / k ^ 2 := by
  apply min_eq_right
  rw [div_le_iff₀ (by positivity), one_mul]
  exact one_le_pow₀ hk

section consts
variable (μ Q : ℝ)

noncomputable def cLow : ℝ := ((Med.Ebar μ Q ^ 2 / μ) ^ 3) ^ 2 * 2
noncomputable def c0 : ℝ := min μ (μ / (2 * Med.Ebar μ Q * Cu μ Q))
noncomputable def cLarge : ℝ := 4 * Med.Ebar μ Q ^ 2 * Med.Pbar μ Q * 2 / c0 μ Q ^ 2
noncomputable def cSmall : ℝ := 4 * (
  (Med.Ebar μ Q * (Cu μ Q / alP μ Q)) ^ 2 * Med.Pbar μ Q * 2 +
  Med.Ebar μ Q ^ 2 * Med.Pbar μ Q * (Med.Nbar Q / (μ * Real.sqrt μ)) ^ 2 * 2 +
  2 * (Med.Ebar μ Q ^ 2 / μ * Cmid μ Q) ^ 2 * (1 + 2 * Med.Ebar μ Q ^ 2 *
    (Med.Pbar μ Q * (2 * ((1 / (2 * Real.sqrt μ)) ^ 2 + (Q / (4 * μ * Real.sqrt μ)) ^ 2)) +
      (Med.Ebar μ Q / μ * Crho μ Q) ^ 2 * 2)) +
  (2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 * Cu μ Q) ^ 2 *
    Med.Ebar μ Q ^ 2 * Med.Pbar μ Q * 2)
/-- the constant of thm:rem -/
noncomputable def cRem : ℝ := cLow μ Q + cSmall μ Q + cLarge μ Q

end consts

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

lemma consts_nonneg : 0 ≤ Med.Pbar μ Q ∧ 0 < Med.Ebar μ Q ∧ 0 < alP μ Q ∧ 0 < Cu μ Q ∧
    0 ≤ Cmid μ Q ∧ 0 ≤ Crho μ Q ∧ 0 ≤ Med.H1bar μ Q ∧ 0 < Med.Nbar Q := by
  have hμ := hZ.hμ; have hQ := hZ.hQ
  have hP : 0 ≤ Med.Pbar μ Q := by
    have := hZ.Abar_nonneg; have := Med.Nbar_pos hQ; unfold Med.Pbar; positivity
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hα := alP_pos hZ hZ'
  have hH := Hbar_nonneg hZ
  have hH1 := H1bar_nonneg hZ
  have hN := Med.Nbar_pos hQ
  have hCu : 0 < Cu μ Q := by
    have : 0 ≤ CdHP μ Q := by unfold CdHP; positivity
    unfold Cu; positivity
  have hCm : 0 ≤ Cmid μ Q := by unfold Cmid Czeta; positivity
  have hCr : 0 ≤ Crho μ Q := by unfold Crho; positivity
  exact ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hN⟩

/-- the band `k ≥ 1` -/
theorem rem_high {K : ℝ} (hK : 1 ≤ K) :
    ∫ k in Ioc 1 K, ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤ (cSmall μ Q + cLarge μ Q) *
      (((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) + ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2) *
        ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) := by
  obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hN⟩ := consts_nonneg hZ hZ'
  have hμ := hZ.hμ; have hQ := hZ.hQ
  set E := Med.Ebar μ Q
  set P := Med.Pbar μ Q
  set L2 := ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2
  set D2 := ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2
  have hL2 : 0 ≤ L2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hD2 : 0 ≤ D2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  set H := L2 + D2
  have hLH : L2 ≤ H := by simp only [H]; linarith
  have hN1 : N1 M M' ^ 2 ≤ 2 * H := N1_sq_le
  have hN0 : 0 ≤ N1 M M' := N1_nonneg
  have hL2o : ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2 = L2 := (integral_Ioc_eq_integral_Ioo).symm
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hc0 : 0 < c0 μ Q := lt_min hμ (by positivity)
  have hS : 0 ≤ cSmall μ Q := by unfold cSmall; positivity
  have hLg : 0 ≤ cLarge μ Q := by unfold cLarge; positivity
  have hHL : 0 ≤ H * L2 := mul_nonneg (by linarith) hL2
  by_cases hsmall : N1 M M' ≤ c0 μ Q
  · have hs1 : N1 M M' ≤ μ := hsmall.trans (min_le_left _ _)
    have hs2 : Cu μ Q * N1 M M' ≤ μ / (2 * E) := by
      have h := hsmall.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h
      rw [le_div_iff₀ (by positivity)]; nlinarith
    refine (rem_int_small hZ hZ' hK hs1 hs2).trans ?_
    rw [hL2o]
    have hf := fmain_sq_le hZ hZ'
    have hg := g0_sq_le hZ hZ'
    set A1 := (E * (Cu μ Q / alP μ Q)) ^ 2 * P
    set A2 := E ^ 2 * P * (Med.Nbar Q / (μ * Real.sqrt μ)) ^ 2
    set cC := 2 * (E ^ 2 / μ * Cmid μ Q) ^ 2
    set Cg := 2 * ((1 / (2 * Real.sqrt μ)) ^ 2 + (Q / (4 * μ * Real.sqrt μ)) ^ 2)
    set A3 := cC * (1 + 2 * E ^ 2 * (P * Cg + (E / μ * Crho μ Q) ^ 2 * 2))
    set cD := 2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (E ^ 2 / μ) / alP μ Q ^ 2
    set A4 := (cD * Cu μ Q) ^ 2 * E ^ 2 * P
    have x1 : (E * (Cu μ Q * N1 M M' / alP μ Q)) ^ 2 * (P * L2) ≤ A1 * 2 * (H * L2) := by
      calc _ = A1 * (N1 M M' ^ 2 * L2) := by simp only [A1]; ring
        _ ≤ A1 * ((2 * H) * L2) := by gcongr
        _ = _ := by ring
    have x2 : E ^ 2 * (P * ∫ s in Ioo (0:ℝ) 1, fmain M M' s ^ 2) ≤ A2 * 2 * (H * L2) := by
      calc _ ≤ E ^ 2 * (P * ((Med.Nbar Q / (μ * Real.sqrt μ) * N1 M M') ^ 2 * L2)) := by gcongr
        _ = A2 * (N1 M M' ^ 2 * L2) := by simp only [A2]; ring
        _ ≤ A2 * ((2 * H) * L2) := by gcongr
        _ = _ := by ring
    have x3 : cC * (L2 ^ 2 * 1 + L2 * (2 * E ^ 2 * ((P * ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2) +
        (E / μ * Crho μ Q * N1 M M') ^ 2))) ≤ A3 * (H * L2) := by
      have hg' : P * ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2 ≤ P * (Cg * H) := by
        gcongr
      have hn' : (E / μ * Crho μ Q * N1 M M') ^ 2 ≤ (E / μ * Crho μ Q) ^ 2 * (2 * H) := by
        rw [mul_pow]; gcongr
      have hL22 : L2 ^ 2 * 1 ≤ L2 * H := by nlinarith
      calc _ ≤ cC * (L2 * H + L2 * (2 * E ^ 2 * (P * (Cg * H) + (E / μ * Crho μ Q) ^ 2 * (2 * H)))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hL22 ?_) (by positivity)
            gcongr
          _ = A3 * (H * L2) := by simp only [A3]; ring
    have x4 : (cD * (Cu μ Q * N1 M M')) ^ 2 * E ^ 2 * (P * L2) ≤ A4 * 2 * (H * L2) := by
      calc _ = A4 * (N1 M M' ^ 2 * L2) := by simp only [A4]; ring
        _ ≤ A4 * ((2 * H) * L2) := by gcongr
        _ = _ := by ring
    have hsum : 4 * ((E * (Cu μ Q * N1 M M' / alP μ Q)) ^ 2 * (P * L2) +
        E ^ 2 * (P * ∫ s in Ioo (0:ℝ) 1, fmain M M' s ^ 2) +
        cC * (L2 ^ 2 * 1 + L2 * (2 * E ^ 2 * ((P * ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2) +
          (E / μ * Crho μ Q * N1 M M') ^ 2))) +
        (cD * (Cu μ Q * N1 M M')) ^ 2 * E ^ 2 * (P * L2)) ≤ cSmall μ Q * (H * L2) := by
      have : cSmall μ Q = 4 * (A1 * 2 + A2 * 2 + A3 + A4 * 2) := by
        rfl
      rw [this]; nlinarith
    refine hsum.trans ?_
    rw [add_mul]; have := mul_nonneg hLg hHL; linarith
  · push Not at hsmall
    refine (rem_int_large hZ hZ' hK).trans ?_
    rw [hL2o]
    have h1 : 1 ≤ N1 M M' ^ 2 / c0 μ Q ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hc0.le hsmall.le 2
    have h2 : 4 * E ^ 2 * P * L2 ≤ cLarge μ Q * (H * L2) := by
      unfold cLarge
      have hq : N1 M M' ^ 2 / c0 μ Q ^ 2 ≤ 2 * H / c0 μ Q ^ 2 := by gcongr
      calc 4 * E ^ 2 * P * L2 = 4 * E ^ 2 * P * L2 * 1 := by ring
        _ ≤ 4 * E ^ 2 * P * L2 * (2 * H / c0 μ Q ^ 2) := by
            gcongr; exact h1.trans hq
        _ = _ := by ring
    rw [add_mul]; have := mul_nonneg hS hHL; linarith

omit hZ hZ' in
/-- **thm:rem** (uniform form). For `q, q̃ = q + h ∈ InZ(μ,Q)` and every band `(0,K]`:
`∫_0^K min(1,k⁻²) |R(k)|² dk ≤ C (‖h‖²_{L²(0,1)} + ‖h'‖²_{L²(0,1)}) ‖h‖²_{L²(0,1)}`
with `C = cRem μ Q` depending only on `(μ,Q)`; the integrand is integrable. -/
theorem thm_rem : ∀ M M' : Med, M.InZ μ Q → M'.InZ μ Q → ∀ K : ℝ,
    IntegrableOn (fun k => omg k * ‖Rem M M' k‖ ^ 2) (Ioc 0 K) ∧
    ∫ k in Ioc 0 K, omg k * ‖Rem M M' k‖ ^ 2 ≤ cRem μ Q *
      (((∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) + ∫ x in Ioc (0:ℝ) 1, (M'.q1 x - M.q1 x) ^ 2) *
        ∫ x in Ioc (0:ℝ) 1, (M'.q x - M.q x) ^ 2) := by
  intro M M' hZ hZ' K
  have hint := fun K => integrableOn_Rem hZ hZ' K omg omg_meas omg_bounds
  refine ⟨hint K, ?_⟩
  obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1, hN⟩ := consts_nonneg hZ hZ'
  have hμ := hZ.hμ; have hQ := hZ.hQ
  set L2 := ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2
  set D2 := ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2
  have hL2 : 0 ≤ L2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hD2 : 0 ≤ D2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hHL : 0 ≤ (L2 + D2) * L2 := by positivity
  change ∫ k in Ioc 0 K, omg k * ‖Rem M M' k‖ ^ 2 ≤ cRem μ Q * ((L2 + D2) * L2)
  set K' := max K 1
  have hK' : 1 ≤ K' := le_max_right _ _
  have hnn : ∀ k, 0 ≤ omg k * ‖Rem M M' k‖ ^ 2 := fun k => mul_nonneg (omg_bounds k).1 (by positivity)
  have h1 : ∫ k in Ioc 0 K, omg k * ‖Rem M M' k‖ ^ 2 ≤ ∫ k in Ioc 0 K', omg k * ‖Rem M M' k‖ ^ 2 :=
    setIntegral_mono_set (hint K') (Eventually.of_forall hnn)
      (Eventually.of_forall (Ioc_subset_Ioc_right (le_max_left _ _)))
  have hU : Ioc (0:ℝ) K' = Ioc 0 1 ∪ Ioc 1 K' := (Ioc_union_Ioc_eq_Ioc zero_le_one hK').symm
  have h2 : ∫ k in Ioc 0 K', omg k * ‖Rem M M' k‖ ^ 2 =
      (∫ k in Ioc 0 1, omg k * ‖Rem M M' k‖ ^ 2) + ∫ k in Ioc 1 K', omg k * ‖Rem M M' k‖ ^ 2 := by
    rw [hU]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hint K').mono_set (hU ▸ subset_union_left)) ((hint K').mono_set (hU ▸ subset_union_right))
  -- low frequencies
  have hlow : ∫ k in Ioc 0 1, omg k * ‖Rem M M' k‖ ^ 2 ≤ cLow μ Q * ((L2 + D2) * L2) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun k hk => by rw [omg_of_le_one hk, one_mul]]
    refine (rem_int_low hZ hZ').trans ?_
    have a1 := L1_sq_le (M := M) (M' := M')
    have a2 := L1_le_N1 (M := M) (M' := M')
    have a3 := N1_sq_le (M := M) (M' := M')
    set l := ∫ t in (0:ℝ)..1, |hd M M' t|
    have hl : 0 ≤ l := intervalIntegral.integral_nonneg zero_le_one fun t _ => abs_nonneg _
    have hl2 : l ^ 2 ≤ N1 M M' ^ 2 := pow_le_pow_left₀ hl a2 2
    have hl4 : (l ^ 2) ^ 2 ≤ 2 * ((L2 + D2) * L2) := by
      calc (l ^ 2) ^ 2 = l ^ 2 * l ^ 2 := by ring
        _ ≤ N1 M M' ^ 2 * L2 := mul_le_mul hl2 a1 (by positivity) (by positivity)
        _ ≤ 2 * (L2 + D2) * L2 := by gcongr
        _ = _ := by ring
    calc ((Med.Ebar μ Q ^ 2 / μ) ^ 3 * l ^ 2) ^ 2 = ((Med.Ebar μ Q ^ 2 / μ) ^ 3) ^ 2 * (l ^ 2) ^ 2 := by ring
      _ ≤ ((Med.Ebar μ Q ^ 2 / μ) ^ 3) ^ 2 * (2 * ((L2 + D2) * L2)) := by gcongr
      _ = _ := by unfold cLow; ring
  -- high frequencies
  have hhigh : ∫ k in Ioc 1 K', omg k * ‖Rem M M' k‖ ^ 2 ≤ (cSmall μ Q + cLarge μ Q) * ((L2 + D2) * L2) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun k hk => by
      rw [omg_of_ge_one hk.1.le, one_div_mul_eq_div]]
    exact rem_high hZ hZ' hK'
  rw [h2] at h1
  have : cRem μ Q = cLow μ Q + (cSmall μ Q + cLarge μ Q) := by unfold cRem; ring
  rw [this, add_mul]
  linarith

end PaperVerify.RLM
