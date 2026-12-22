import PaperVerify.RLMRemSetup

/-! # thm:rem — bounds for `u_w` (pointwise and Plancherel, eq:uw) -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

lemma integral_inv_sq_Ioc {K : ℝ} (hK : 1 ≤ K) :
    IntegrableOn (fun k : ℝ => 1 / k ^ 2) (Ioc 1 K) ∧ ∫ k in Ioc 1 K, 1 / k ^ 2 ≤ 1 := by
  have hc : ContinuousOn (fun k : ℝ => 1 / k ^ 2) (Icc 1 K) :=
    continuousOn_const.div (continuousOn_pow 2) fun k hk => by
      have : 0 < k := by linarith [hk.1]
      exact pow_ne_zero 2 this.ne'
  have hi : IntervalIntegrable (fun k : ℝ => 1 / k ^ 2) volume 1 K :=
    (hc.mono (by rw [uIcc_of_le hK])).intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hK).1 hi, ?_⟩
  rw [← intervalIntegral.integral_of_le hK]
  have hd : ∀ k ∈ uIcc 1 K, HasDerivAt (fun k : ℝ => -1 / k) (1 / k ^ 2) k := by
    intro k hk
    rw [uIcc_of_le hK] at hk
    have hk0 : k ≠ 0 := by linarith [hk.1]
    have := (hasDerivAt_inv hk0).const_mul (-1)
    convert this using 1
    · funext y; ring
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have : 0 < K := by linarith
  have : 0 ≤ 1 / K := by positivity
  linarith [show -1 / K - -1 / (1:ℝ) = 1 - 1 / K by ring]

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

/-- `N₁(h) = ∫₀¹ (|h'| + |h|)` -/
noncomputable def N1 (M M' : Med) : ℝ := ∫ s in (0:ℝ)..1, (|hd1 M M' s| + |hd M M' s|)

omit hZ hZ' in
lemma intervalIntegrable_N1 (M M' : Med) (a b : ℝ) :
    IntervalIntegrable (fun s => |hd1 M M' s| + |hd M M' s|) volume a b :=
  ((continuous_hd1 M M').abs.add (continuous_hd M M').abs).intervalIntegrable _ _

/-- `∫_x^1 ‖(h/P)' Φ‖ ≤ (E/μ) C ∫ (|h'|+|h|)` -/
lemma norm_int_dHP_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ s in x..1, dHP M M' k s * jj M M' k s‖ ≤ Med.Ebar μ Q / μ * CdHP μ Q * N1 M M' := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hC : 0 ≤ CdHP μ Q := by
    have := alP_pos hZ hZ'; have := H1bar_nonneg hZ; have := hZ.hQ; unfold CdHP; positivity
  have hEμ : 0 ≤ Med.Ebar μ Q / μ := by have := hZ.hμ; unfold Med.Ebar; positivity
  have h1 : ‖∫ s in x..1, dHP M M' k s * jj M M' k s‖ ≤
      ∫ s in x..1, Med.Ebar μ Q / μ * CdHP μ Q * (|hd1 M M' s| + |hd M M' s|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.2 (Eventually.of_forall fun s hs => ?_)
      ((intervalIntegrable_N1 M M' x 1).const_mul _)
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hs.1.le, hs.2⟩
    rw [norm_mul]
    calc ‖dHP M M' k s‖ * ‖jj M M' k s‖ ≤ (CdHP μ Q * (|hd1 M M' s| + |hd M M' s|)) * (Med.Ebar μ Q / μ) :=
          mul_le_mul (dHP_norm_le hZ hZ' hk hs') (jj_norm_le hZ hZ' hk0 hs') (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, N1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
    (Eventually.of_forall fun s => by positivity) (intervalIntegrable_N1 M M' 0 1)

/-- pointwise bound `|u_w| ≤ C N₁(h)` -/
lemma uw_norm_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖uw M M' k x‖ ≤ Med.Ebar μ Q * (Med.Ebar μ Q / μ * CdHP μ Q * N1 M M') := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hj := jj_norm_ge hZ hZ' hk0 hx
  have hjp : 0 < ‖jj M M' k x‖ := lt_of_lt_of_le (by positivity) hj
  rw [uw, norm_div, div_le_iff₀ hjp]
  calc _ ≤ Med.Ebar μ Q / μ * CdHP μ Q * N1 M M' := norm_int_dHP_le hZ hZ' hk hx
    _ = Med.Ebar μ Q * (Med.Ebar μ Q / μ * CdHP μ Q * N1 M M') * (1 / Med.Ebar μ Q) := by
        field_simp
    _ ≤ _ := by
        have : 0 ≤ Med.Ebar μ Q * (Med.Ebar μ Q / μ * CdHP μ Q * N1 M M') := by
          have := alP_pos hZ hZ'; have := H1bar_nonneg hZ; have := hZ.hQ; have := hZ.hμ
          have : 0 ≤ N1 M M' := intervalIntegral.integral_nonneg zero_le_one fun s _ => by positivity
          unfold CdHP; positivity
        exact mul_le_mul_of_nonneg_left hj this

omit hZ' in
lemma continuous_nu_M : Continuous (nu M.q) :=
  Real.continuous_sqrt.comp (continuous_const.add M.qc)

lemma continuous_g0 : Continuous (g0 M M') := by
  have hS : Continuous (Sg M M') := (continuous_nu_M hZ).add (continuous_nu_M hZ')
  have hS' : Continuous (Sg' M M') :=
    (continuous_nu' M.hμ0 M.hd M.hc1 M.h0 M.hμ).add (continuous_nu' M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ)
  unfold g0
  exact (((continuous_hd1 M M').mul hS).sub ((continuous_hd M M').mul hS')).div (hS.pow 2)
    fun s => pow_ne_zero 2 (by have := Sg_ge hZ hZ' s; have := Real.sqrt_pos.2 hZ.hμ; linarith)

omit hZ hZ' in
lemma integral_Ioo_eq {f : ℝ → ℂ} {x : ℝ} (hx : x ≤ 1) :
    ∫ s in x..1, f s = ∫ s in Ioo x 1, f s := by
  rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]

/-- the remainder part: `|∫_x^1 ((h/P)' - g₀) φφ̃| ≤ (E/μ) C_ρ N₁/|k|` -/
lemma norm_int_rho_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ s in x..1, (dHP M M' k s - g0 M M' s) * jj M M' k s‖ ≤
      Med.Ebar μ Q / μ * Crho μ Q * N1 M M' / |k| := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := by linarith
  have hC : 0 ≤ Crho μ Q := by
    have := alP_pos hZ hZ'; have := H1bar_nonneg hZ; have := Hbar_nonneg hZ; have := hZ.hQ
    have := Med.Nbar_pos hZ.hQ; have := hZ.hμ; unfold Crho; positivity
  have hEμ : 0 ≤ Med.Ebar μ Q / μ := by have := hZ.hμ; unfold Med.Ebar; positivity
  have h1 : ‖∫ s in x..1, (dHP M M' k s - g0 M M' s) * jj M M' k s‖ ≤
      ∫ s in x..1, Med.Ebar μ Q / μ * Crho μ Q / |k| * (|hd1 M M' s| + |hd M M' s|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.2 (Eventually.of_forall fun s hs => ?_)
      ((intervalIntegrable_N1 M M' x 1).const_mul _)
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hs.1.le, hs.2⟩
    rw [norm_mul]
    calc _ ≤ (Crho μ Q * (|hd1 M M' s| + |hd M M' s|) / |k|) * (Med.Ebar μ Q / μ) :=
          mul_le_mul (dHP_sub_le hZ hZ' hk hs') (jj_norm_le hZ hZ' hk0 hs') (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, N1]
  have := intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
    (Eventually.of_forall fun s => by positivity) (intervalIntegrable_N1 M M' 0 1)
  calc _ ≤ Med.Ebar μ Q / μ * Crho μ Q / |k| * ∫ s in (0:ℝ)..1, (|hd1 M M' s| + |hd M M' s|) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- `u_w = (∫_x^1 g₀ φφ̃ + ∫_x^1 ((h/P)'-g₀) φφ̃) / φφ̃(x)` -/
lemma uw_split {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    uw M M' k x = ((∫ s in Ioo x 1, (g0 M M' s : ℂ) * jj M M' k s) +
      ∫ s in x..1, (dHP M M' k s - g0 M M' s) * jj M M' k s) / jj M M' k x := by
  have hsub : uIcc x 1 ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl
  have hg : Continuous fun s => (g0 M M' s : ℂ) * jj M M' k s :=
    (Complex.continuous_ofReal.comp (continuous_g0 hZ hZ')).mul (continuous_jj M M' k)
  have hr : IntervalIntegrable (fun s => (dHP M M' k s - g0 M M' s) * jj M M' k s) volume x 1 :=
    ((((continuousOn_dHP hZ hZ' hk).mono hsub).sub
      (Complex.continuous_ofReal.comp (continuous_g0 hZ hZ')).continuousOn).mul
      (continuous_jj M M' k).continuousOn).intervalIntegrable
  have e : ∫ s in x..1, dHP M M' k s * jj M M' k s = (∫ s in x..1, (g0 M M' s : ℂ) * jj M M' k s) +
      ∫ s in x..1, (dHP M M' k s - g0 M M' s) * jj M M' k s := by
    rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) hr]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [uw, e, integral_Ioo_eq hx.2]

/-- **eq:uw** (`u_w` is uniformly square integrable in `k ≥ 1`) -/
theorem uw_planch {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {K : ℝ} (hK : 1 ≤ K) :
    ∫ k in Ioc 1 K, ‖uw M M' k x‖ ^ 2 ≤
      2 * Med.Ebar μ Q ^ 2 * ((Med.Pbar μ Q * ∫ s in Ioo x 1, ‖(g0 M M' s : ℂ)‖ ^ 2) +
        (Med.Ebar μ Q / μ * Crho μ Q * N1 M M') ^ 2) := by
  set E := Med.Ebar μ Q
  have hE : 0 < E := by unfold E Med.Ebar; positivity
  have hg0c := Complex.continuous_ofReal.comp (continuous_g0 hZ hZ')
  have hg1 : IntegrableOn (fun s => (g0 M M' s : ℂ)) (Ioo x 1) :=
    (hg0c.continuousOn.integrableOn_Icc (a := x) (b := 1)).mono_set Ioo_subset_Icc_self
  have hg2 : IntegrableOn (fun s => ‖(g0 M M' s : ℂ)‖ ^ 2) (Ioo x 1) :=
    ((hg0c.norm.pow 2).continuousOn.integrableOn_Icc (a := x) (b := 1)).mono_set Ioo_subset_Icc_self
  obtain ⟨hAi, hA⟩ := Med.planch_phys hZ hZ' hx.1 hg1 hg2
  set A : ℝ → ℂ := fun k => ∫ s in Ioo x 1, (g0 M M' s : ℂ) * (jost M.q k s * jost M'.q k s)
  set c := E / μ * Crho μ Q * N1 M M'
  obtain ⟨hii, hil⟩ := integral_inv_sq_Ioc hK
  have hpt : ∀ k ∈ Ioc 1 K, ‖uw M M' k x‖ ^ 2 ≤ 2 * E ^ 2 * ‖A k‖ ^ 2 + 2 * E ^ 2 * c ^ 2 * (1 / k ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ |k| := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1.le
    have hk0 : k ≠ 0 := by linarith [hk.1]
    have hj := jj_norm_ge hZ hZ' hk0 hx
    have hjp : 0 < ‖jj M M' k x‖ := lt_of_lt_of_le (by positivity) hj
    have hB := norm_int_rho_le hZ hZ' hk1 hx
    rw [uw_split hZ hZ' hk0 hx, norm_div]
    set B := ∫ s in x..1, (dHP M M' k s - g0 M M' s) * jj M M' k s
    have hA' : ∫ s in Ioo x 1, (g0 M M' s : ℂ) * jj M M' k s = A k := rfl
    rw [hA']
    have h1 : ‖A k + B‖ / ‖jj M M' k x‖ ≤ E * (‖A k‖ + ‖B‖) := by
      rw [div_le_iff₀ hjp]
      calc ‖A k + B‖ ≤ ‖A k‖ + ‖B‖ := norm_add_le _ _
        _ = E * (‖A k‖ + ‖B‖) * (1 / E) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hj (by positivity)
    have hBk : ‖B‖ ≤ c / k := by rwa [abs_of_pos (by linarith [hk.1])] at hB
    have hck : ‖B‖ ^ 2 ≤ c ^ 2 * (1 / k ^ 2) := by
      calc ‖B‖ ^ 2 ≤ (c / k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBk 2
        _ = _ := by ring
    calc (‖A k + B‖ / ‖jj M M' k x‖) ^ 2 ≤ (E * (‖A k‖ + ‖B‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ 2 * E ^ 2 * ‖A k‖ ^ 2 + 2 * E ^ 2 * ‖B‖ ^ 2 := by
          nlinarith [sq_nonneg (‖A k‖ - ‖B‖), sq_nonneg E]
      _ ≤ _ := by nlinarith [sq_nonneg E]
  have hRi : IntegrableOn (fun k => 2 * E ^ 2 * ‖A k‖ ^ 2 + 2 * E ^ 2 * c ^ 2 * (1 / k ^ 2)) (Ioc 1 K) :=
    (hAi.integrableOn.const_mul _).add (hii.const_mul _)
  calc ∫ k in Ioc 1 K, ‖uw M M' k x‖ ^ 2
      ≤ ∫ k in Ioc 1 K, (2 * E ^ 2 * ‖A k‖ ^ 2 + 2 * E ^ 2 * c ^ 2 * (1 / k ^ 2)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun k => by positivity) hRi
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
    _ = 2 * E ^ 2 * (∫ k in Ioc 1 K, ‖A k‖ ^ 2) + 2 * E ^ 2 * c ^ 2 * ∫ k in Ioc 1 K, 1 / k ^ 2 := by
        rw [integral_add (hAi.integrableOn.const_mul _) (hii.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ 2 * E ^ 2 * (Med.Pbar μ Q * ∫ s in Ioo x 1, ‖(g0 M M' s : ℂ)‖ ^ 2) + 2 * E ^ 2 * c ^ 2 * 1 := by
        gcongr
        exact (setIntegral_le_integral hAi (Eventually.of_forall fun k => by positivity)).trans hA
    _ = _ := by ring

end PaperVerify.RLM
