import PaperVerify.RLMImpBounds
import PaperVerify.RLMPlanch
import PaperVerify.RLMJointMeas

/-! # lem:planch in physical variables (one and two media, uniform constants)

`∫_ℝ |∫_t^1 g(s) φ₊(s,k) φ̃₊(s,k) ds|² dk ≤ C ‖g‖²_{L²(t,1)}` for `q, q̃` in the class `InZ(μ,Q)`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

namespace Med

variable (M : Med)

lemma X_of_ge {s : ℝ} (hs : M.T1 ≤ s) : M.X s = 1 + (s - M.T1) := by
  have h : M.tau (1 + (s - M.T1)) = s := by rw [M.tau_of_ge (by linarith)]; ring
  calc M.X s = M.X (M.tau (1 + (s - M.T1))) := by rw [h]
    _ = _ := M.X_tau _

lemma mfun_of_ge {k s : ℝ} (hs : M.T1 ≤ s) : M.mfun k s = 1 := by
  have hX := M.X_of_ge hs
  have h1 : (1:ℝ) ≤ M.X s := by rw [hX]; linarith
  simp only [mfun, psi, Psi]
  rw [hX, M.w_eq_one (show 1 + (s - M.T1) ∉ Ioo (0:ℝ) 1 from fun h => by linarith [h.2]),
    jost_of_ge M.qc M.h0 (by linarith)]
  push_cast
  rw [mul_one, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [show -(I * k * s) + (-(I * k * (1 - M.T1)) + I * k * (1 + (s - M.T1))) = 0 by ring,
    Complex.exp_zero]

/-- `m = m̃` with any common cut-off `T ≥ T₁` -/
theorem mfun_eq_mt_of_le {T : ℝ} (hT : M.T1 ≤ T) {k : ℝ} (hk : k ≠ 0) {s : ℝ}
    (hs : s ∈ Icc 0 M.T1) : M.mfun k s = PaperVerify.TransOp.mt M.Vg T k s := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (M.continuous_mfun k).continuousOn
  have hz : ∀ τ σ, M.T1 < σ → (cexp (2 * I * k * (σ - τ)) - 1) / (2 * I * k) * (M.Vg σ : ℂ) *
      M.mfun k σ = 0 := by
    intro τ σ hσ
    rw [Vg, indicator_of_notMem (fun h => by linarith [h.2])]; simp
  refine PaperVerify.TransOp.jost_eq_mt hA0 M.Vg_measurable hA hk (le_trans M.T1_pos.le hT)
    (M.continuous_mfun k).measurable hP (fun τ hτ => ?_) s ⟨hs.1, hs.2.trans hT⟩
  by_cases h1 : τ ≤ M.T1
  · rw [M.mfun_jost hk ⟨hτ.1, h1⟩]
    congr 1
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hT) fun σ hσ => ?_).symm
    exact hz τ σ (by by_contra h; exact hσ.2 ⟨hσ.1.1, not_lt.1 h⟩)
  · push_neg at h1
    rw [M.mfun_of_ge h1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℂ))
      (fun σ hσ => hz τ σ (lt_trans h1 hσ.1))]
    simp

/-- `φ₊(x) = e^{ik(1-T₁)} e^{ikτ(x)} m̃(τ(x)) / w(x)` on `[0,1]` -/
theorem jost_eq_mt {T : ℝ} (hT : M.T1 ≤ T) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    jost M.q k x = cexp (I * k * (1 - M.T1)) *
      (cexp (I * k * M.tau x) * PaperVerify.TransOp.mt M.Vg T k (M.tau x)) / (M.w x : ℂ) := by
  have hP : M.Psi k x = cexp (I * k * M.tau x) * M.Mx k x := by
    rw [M.Psi_eq_psi_tau, M.psi_eq_e_mfun]; rfl
  rw [Mx, M.mfun_eq_mt_of_le hT hk (M.tau_mem_Icc hx)] at hP
  rw [← hP]
  simp only [Psi]
  have hw : (M.w x : ℂ) ≠ 0 := by exact_mod_cast (M.w_pos x).ne'
  field_simp
  rw [mul_assoc, ← Complex.exp_add,
    show I * (k:ℂ) * (1 - (M.T1:ℂ)) + -(I * k * (1 - M.T1)) = 0 by ring, Complex.exp_zero, mul_one]

lemma w_measurable : Measurable M.w := by
  unfold w; exact (measurable_const.add M.qc.measurable).pow_const _

end Med

/-- `(∫_S F)² ≤ ∫_S F²` when `|S| ≤ 1` -/
lemma sq_setIntegral_le {S : Set ℝ} (hS : MeasurableSet S) (hm : volume S ≤ 1) {F : ℝ → ℝ}
    (hF1 : IntegrableOn F S) (hF2 : IntegrableOn (fun s => F s ^ 2) S) :
    (∫ s in S, F s) ^ 2 ≤ ∫ s in S, F s ^ 2 := by
  set c := ∫ s in S, F s
  have hfin : volume S < ⊤ := lt_of_le_of_lt hm ENNReal.one_lt_top
  have hc : IntegrableOn (fun _ => c ^ 2) S := integrableOn_const (hs := hfin.ne)
  have h1 : ∫ s in S, 2 * c * F s ≤ ∫ s in S, (F s ^ 2 + c ^ 2) :=
    setIntegral_mono_on (hF1.const_mul _) (hF2.add hc) hS fun s _ => by
      nlinarith [sq_nonneg (F s - c)]
  rw [MeasureTheory.integral_const_mul, integral_add hF2 hc, setIntegral_const] at h1
  have hm' : volume.real S ≤ 1 := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono ENNReal.one_ne_top hm; simpa using this
  have : volume.real S * c ^ 2 ≤ c ^ 2 := by
    nlinarith [sq_nonneg c, measureReal_nonneg (μ := volume) (s := S)]
  rw [smul_eq_mul] at h1
  nlinarith

namespace Med

/-- the constant of the physical Plancherel estimate -/
noncomputable def Pbar (μ Q : ℝ) : ℝ :=
  4 * (2 * π / (2 * Real.sqrt μ) +
    2 * (2 * π * (2 * Nbar Q * (Abar μ Q * Nbar Q * Real.exp (Abar μ Q * Nbar Q ^ 2) / 2) ^ 2)) +
    (2 * Nbar Q * (Abar μ Q * Nbar Q * Real.exp (Abar μ Q * Nbar Q ^ 2) / 2)) ^ 2 *
      (2 * π * (2 * Nbar Q * (Abar μ Q * Nbar Q * Real.exp (Abar μ Q * Nbar Q ^ 2) / 2) ^ 2))) / μ

/-- **lem:planch (physical form)**: for `q, q̃ ∈ InZ(μ,Q)` and `0 ≤ a ≤ 1`,
`∫_ℝ |∫_a^1 g φ₊ φ̃₊|² dk ≤ P ‖g‖²_{L²(a,1)}`. -/
theorem planch_phys {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {a : ℝ}
    (ha : 0 ≤ a) {g : ℝ → ℂ} (hg1 : IntegrableOn g (Ioo a 1))
    (hg2 : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioo a 1)) :
    Integrable (fun k : ℝ => ‖∫ s in Ioo a 1, g s * (jost M.q k s * jost M'.q k s)‖ ^ 2) ∧
    ∫ k : ℝ, ‖∫ s in Ioo a 1, g s * (jost M.q k s * jost M'.q k s)‖ ^ 2 ≤
      Pbar μ Q * ∫ s in Ioo a 1, ‖g s‖ ^ 2 := by
  set S := Ioo a 1
  set T := Nbar Q
  have hμ := hZ.hμ
  have hT : 0 ≤ T := (Nbar_pos hZ.hQ).le
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hSi : ∀ s ∈ S, s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨ha.trans hs.1.le, hs.2.le⟩
  set g' : ℝ → ℂ := fun s => g s / ((M.w s : ℂ) * (M'.w s : ℂ))
  have hww : ∀ s, Real.sqrt μ ≤ M.w s * M'.w s := by
    intro s
    have h1 := M.w_ge hZ s
    have h2 := M'.w_ge hZ' s
    have : Real.sqrt (Real.sqrt μ) * Real.sqrt (Real.sqrt μ) = Real.sqrt μ :=
      Real.mul_self_sqrt hsμ.le
    rw [← this]
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (M.w_pos s).le
  have hg'n : ∀ s, ‖g' s‖ = ‖g s‖ / (M.w s * M'.w s) := by
    intro s
    simp only [g', norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (M.w_pos s), abs_of_pos (M'.w_pos s)]
  have hg'le : ∀ s, ‖g' s‖ ≤ ‖g s‖ / Real.sqrt μ := fun s => by
    rw [hg'n]; exact div_le_div_of_nonneg_left (norm_nonneg _) hsμ (hww s)
  have hg'm : AEStronglyMeasurable g' (volume.restrict S) :=
    (hg1.aemeasurable.div ((Complex.measurable_ofReal.comp M.w_measurable).mul
        (Complex.measurable_ofReal.comp M'.w_measurable)).aemeasurable).aestronglyMeasurable
  have hg'1 : IntegrableOn g' S :=
    Integrable.mono (hg1.norm.div_const (Real.sqrt μ)) hg'm (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hg'le s)
  have hg'2 : IntegrableOn (fun s => ‖g' s‖ ^ 2) S :=
    Integrable.mono (hg2.div_const μ) (hg'm.norm.pow 2) (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      calc ‖g' s‖ ^ 2 ≤ (‖g s‖ / Real.sqrt μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg'le s) 2
        _ = ‖g s‖ ^ 2 / μ := by rw [div_pow, Real.sq_sqrt hμ.le])
  -- the transformation-operator estimate
  have hTO := PaperVerify.TransOp.lem_planch_TO (A := Abar μ Q) (T := T) hZ.Abar_nonneg
    M.Vg_measurable M'.Vg_measurable hZ.Vg_le hZ'.Vg_le hT (m := 2 * Real.sqrt μ) (by positivity)
    M.tau_continuous.measurable M'.tau_continuous.measurable
    (fun s hs => ⟨(M.tau_mem_Icc (hSi s hs)).1, (M.tau_mem_Icc (hSi s hs)).2.trans hZ.T1_le⟩)
    (fun s hs => ⟨(M'.tau_mem_Icc (hSi s hs)).1, (M'.tau_mem_Icc (hSi s hs)).2.trans hZ'.T1_le⟩)
    (φ' := fun s => nu M.q s + nu M'.q s)
    (fun s _ => (M.hasDerivAt_tau s).add (M'.hasDerivAt_tau s))
    (fun s _ => by linarith [hZ.nu_ge s, hZ'.nu_ge s]) hg'1 hg'2
  -- the integrands agree for `k ≠ 0`
  have hae : (fun k : ℝ => ‖∫ s in S, g s * (jost M.q k s * jost M'.q k s)‖ ^ 2) =ᵐ[volume]
      fun k : ℝ => ‖∫ s in S, g' s *
        ((cexp (I * k * M.tau s) * PaperVerify.TransOp.mt M.Vg T k (M.tau s)) *
         (cexp (I * k * M'.tau s) * PaperVerify.TransOp.mt M'.Vg T k (M'.tau s)))‖ ^ 2 := by
    have h0 : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by
      have : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun k hk => hk
    filter_upwards [h0] with k hk
    set c : ℂ := cexp (I * k * (1 - M.T1)) * cexp (I * k * (1 - M'.T1))
    have hc : ‖c‖ = 1 := by
      simp only [c, norm_mul]
      rw [show I * (k:ℂ) * (1 - (M.T1:ℂ)) = ((k * (1 - M.T1) : ℝ) : ℂ) * I by push_cast; ring,
        show I * (k:ℂ) * (1 - (M'.T1:ℂ)) = ((k * (1 - M'.T1) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have heq : ∫ s in S, g s * (jost M.q k s * jost M'.q k s) = c * ∫ s in S, g' s *
        ((cexp (I * k * M.tau s) * PaperVerify.TransOp.mt M.Vg T k (M.tau s)) *
         (cexp (I * k * M'.tau s) * PaperVerify.TransOp.mt M'.Vg T k (M'.tau s))) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hw : (M.w s : ℂ) ≠ 0 := by exact_mod_cast (M.w_pos s).ne'
      have hw' : (M'.w s : ℂ) ≠ 0 := by exact_mod_cast (M'.w_pos s).ne'
      simp only [g', c]
      rw [M.jost_eq_mt hZ.T1_le hk (hSi s hs), M'.jost_eq_mt hZ'.T1_le hk (hSi s hs)]
      field_simp
      rfl
    rw [heq, norm_mul, hc, one_mul]
  refine ⟨hTO.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  refine hTO.2.trans ?_
  -- bound `‖g'‖` by `‖g‖`
  have hX : ∫ s in S, ‖g' s‖ ^ 2 ≤ (∫ s in S, ‖g s‖ ^ 2) / μ := by
    rw [← MeasureTheory.integral_div]
    refine setIntegral_mono_on hg'2 (hg2.div_const μ) measurableSet_Ioo fun s _ => ?_
    calc ‖g' s‖ ^ 2 ≤ (‖g s‖ / Real.sqrt μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg'le s) 2
      _ = ‖g s‖ ^ 2 / μ := by rw [div_pow, Real.sq_sqrt hμ.le]
  have hvol : volume S ≤ 1 := by
    simp only [S, Real.volume_Ioo]
    rw [ENNReal.ofReal_le_one]; linarith
  have hY : (∫ s in S, ‖g' s‖) ^ 2 ≤ ∫ s in S, ‖g' s‖ ^ 2 :=
    sq_setIntegral_le measurableSet_Ioo hvol hg'1.norm hg'2
  set X := ∫ s in S, ‖g' s‖ ^ 2
  set G := ∫ s in S, ‖g s‖ ^ 2
  have hX0 : 0 ≤ X := setIntegral_nonneg measurableSet_Ioo fun s _ => by positivity
  set Θ := Abar μ Q * T * Real.exp (Abar μ Q * T ^ 2) / 2
  have hΘ : 0 ≤ Θ := by have := hZ.Abar_nonneg; positivity
  have hb : 4 * (2 * π / (2 * Real.sqrt μ) * X + 2 * ((∫ s in S, ‖g' s‖) ^ 2 * (2 * π * (2 * T * Θ ^ 2))) +
      (∫ s in S, ‖g' s‖) ^ 2 * ((2 * T * Θ) ^ 2 * (2 * π * (2 * T * Θ ^ 2)))) ≤
      4 * (2 * π / (2 * Real.sqrt μ) + 2 * (2 * π * (2 * T * Θ ^ 2)) +
        (2 * T * Θ) ^ 2 * (2 * π * (2 * T * Θ ^ 2))) * X := by
    have : 0 ≤ 2 * π * (2 * T * Θ ^ 2) := by positivity
    have : 0 ≤ (2 * T * Θ) ^ 2 * (2 * π * (2 * T * Θ ^ 2)) := by positivity
    nlinarith
  refine hb.trans ?_
  have hK : 0 ≤ 4 * (2 * π / (2 * Real.sqrt μ) + 2 * (2 * π * (2 * T * Θ ^ 2)) +
        (2 * T * Θ) ^ 2 * (2 * π * (2 * T * Θ ^ 2))) := by positivity
  calc _ ≤ 4 * (2 * π / (2 * Real.sqrt μ) + 2 * (2 * π * (2 * T * Θ ^ 2)) +
        (2 * T * Θ) ^ 2 * (2 * π * (2 * T * Θ ^ 2))) * (G / μ) := mul_le_mul_of_nonneg_left hX hK
    _ = Pbar μ Q * G := by simp only [Pbar, Θ, T]; ring

end Med

end PaperVerify.RLM
