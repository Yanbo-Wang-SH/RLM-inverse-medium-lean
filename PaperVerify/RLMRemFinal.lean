import PaperVerify.RLMRemThm

/-! # thm:rem — integration in `k` and the final estimate -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

/-- Plancherel for `S(k) = ∫_a^1 g φφ̃`, restricted to `(1,K]` -/
lemma planch_Ioc {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (K : ℝ) :
    IntegrableOn (fun k => ‖∫ s in Ioo a 1, (g s : ℂ) * jj M M' k s‖ ^ 2) (Ioc 1 K) ∧
    ∫ k in Ioc 1 K, ‖∫ s in Ioo a 1, (g s : ℂ) * jj M M' k s‖ ^ 2 ≤
      Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, g s ^ 2 := by
  have hgc : Continuous fun s => (g s : ℂ) := Complex.continuous_ofReal.comp hg
  have hg1 : IntegrableOn (fun s => (g s : ℂ)) (Ioo a 1) :=
    (hgc.continuousOn.integrableOn_Icc (a := a) (b := 1)).mono_set Ioo_subset_Icc_self
  have hg2 : IntegrableOn (fun s => ‖(g s : ℂ)‖ ^ 2) (Ioo a 1) :=
    ((hgc.norm.pow 2).continuousOn.integrableOn_Icc (a := a) (b := 1)).mono_set Ioo_subset_Icc_self
  obtain ⟨hi, hb⟩ := Med.planch_phys hZ hZ' ha.1 hg1 hg2
  refine ⟨hi.integrableOn, ?_⟩
  have hP : 0 ≤ Med.Pbar μ Q := by
    have := hZ.hμ; have := hZ.hQ; have := hZ.Abar_nonneg; have := Med.Nbar_pos hZ.hQ
    unfold Med.Pbar; positivity
  calc _ ≤ ∫ k, ‖∫ s in Ioo a 1, (g s : ℂ) * jj M M' k s‖ ^ 2 :=
        setIntegral_le_integral hi (Eventually.of_forall fun k => by positivity)
    _ ≤ Med.Pbar μ Q * ∫ s in Ioo a 1, ‖(g s : ℂ)‖ ^ 2 := hb
    _ ≤ Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, g s ^ 2 := by
        gcongr
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact setIntegral_mono_set ((hg.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall fun s => sq_nonneg _)
          (Eventually.of_forall (Ioo_subset_Ioo_left ha.1))

omit hZ hZ' in
lemma measurable_udiff_joint :
    Measurable (fun p : ℝ × ℝ => udiff M.q M'.q p.1 p.2) :=
  (measurable_imp M'.qc M'.h0).sub (measurable_imp M.qc M.h0)

omit hZ hZ' in
lemma measurable_PP_joint : Measurable (fun p : ℝ × ℝ => PP M M' p.1 p.2) :=
  (measurable_imp M.qc M.h0).add (measurable_imp M'.qc M'.h0)

/-- `∫_1^K ∫_0^1 |u_w|² ≤ 2E²(P ∫g₀² + ((E/μ) C_ρ N₁)²)` (Fubini) -/
lemma uw_fubini {K : ℝ} (hK : 1 ≤ K) :
    IntegrableOn (fun k => ∫ t in Ioc (0:ℝ) 1, ‖uw M M' k t‖ ^ 2) (Ioc 1 K) ∧
    ∫ k in Ioc 1 K, ∫ t in Ioc (0:ℝ) 1, ‖uw M M' k t‖ ^ 2 ≤
      2 * Med.Ebar μ Q ^ 2 * ((Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2) +
        (Med.Ebar μ Q / μ * Crho μ Q * N1 M M') ^ 2) := by
  set F : ℝ → ℝ → ℝ := fun k t => ‖udiff M.q M'.q k t - (hd M M' t : ℂ) / PP M M' k t‖ ^ 2
  have hFm : Measurable (Function.uncurry F) := by
    have h1 := measurable_udiff_joint (M := M) (M' := M')
    have h2 := measurable_PP_joint (M := M) (M' := M')
    have h3 : Measurable fun p : ℝ × ℝ => (hd M M' p.2 : ℂ) :=
      Complex.measurable_ofReal.comp ((continuous_hd M M').measurable.comp measurable_snd)
    exact ((h1.sub (h3.div h2)).norm.pow_const 2)
  have hFeq : ∀ k ∈ Ioc (1:ℝ) K, ∀ t ∈ Ioc (0:ℝ) 1, F k t = ‖uw M M' k t‖ ^ 2 := by
    intro k hk t ht
    have hk0 : k ≠ 0 := by linarith [hk.1]
    simp only [F, u_decomp_phys hZ hZ' hk0 (Ioc_subset_Icc_self ht), add_sub_cancel_left]
  have hcongr : ∀ k ∈ Ioc (1:ℝ) K, ∫ t in Ioc (0:ℝ) 1, F k t = ∫ t in Ioc (0:ℝ) 1, ‖uw M M' k t‖ ^ 2 :=
    fun k hk => setIntegral_congr_fun measurableSet_Ioc fun t ht => hFeq k hk t ht
  have hB : ∀ k ∈ Ioc (1:ℝ) K, ∀ t ∈ Ioc (0:ℝ) 1,
      F k t ≤ (Med.Ebar μ Q * (Med.Ebar μ Q / μ * CdHP μ Q * N1 M M')) ^ 2 := by
    intro k hk t ht
    rw [hFeq k hk t ht]
    have hk1 : 1 ≤ |k| := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1.le
    exact pow_le_pow_left₀ (norm_nonneg _) (uw_norm_le hZ hZ' hk1 (Ioc_subset_Icc_self ht)) 2
  have hG : ∀ t ∈ Ioc (0:ℝ) 1, ∫ k in Ioc 1 K, F k t ≤
      2 * Med.Ebar μ Q ^ 2 * ((Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2) +
        (Med.Ebar μ Q / μ * Crho μ Q * N1 M M') ^ 2) := by
    intro t ht
    rw [setIntegral_congr_fun measurableSet_Ioc fun k hk => hFeq k hk t ht]
    refine (uw_planch hZ hZ' (Ioc_subset_Icc_self ht) hK).trans ?_
    have hP : 0 ≤ Med.Pbar μ Q := by
      have := hZ.hμ; have := hZ.hQ; have := hZ.Abar_nonneg; have := Med.Nbar_pos hZ.hQ
      unfold Med.Pbar; positivity
    have hgc := continuous_g0 hZ hZ'
    gcongr
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact setIntegral_mono_set ((hgc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun s => sq_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_left ht.1.le))
  obtain ⟨hi, hb⟩ := fubini_bound hFm (fun k t => by positivity) hB hG
  refine ⟨hi.congr_fun (fun k hk => hcongr k hk) measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hcongr]
  exact hb

/-- `∫_1^K ∫_0^1 |∫_t^1 h φφ̃|² ≤ P ∫h²` (Fubini) -/
lemma St_fubini {K : ℝ} :
    IntegrableOn (fun k => ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2) (Ioc 1 K) ∧
    ∫ k in Ioc 1 K, ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 ≤
      Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2 := by
  set F : ℝ → ℝ → ℝ := fun k t => ‖∫ s in t..1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2
  have hjm : Measurable fun p : ℝ × ℝ => (hd M M' p.2 : ℂ) * jj M M' p.1 p.2 :=
    (Complex.measurable_ofReal.comp ((continuous_hd M M').measurable.comp measurable_snd)).mul
      ((measurable_jost M.qc M.h0).mul (measurable_jost M'.qc M'.h0))
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_param_integral (F := fun k s => (hd M M' s : ℂ) * jj M M' k s) hjm
      (fun k => (Complex.continuous_ofReal.comp (continuous_hd M M')).mul (continuous_jj M M' k))).norm.pow_const 2)
  have hFeq : ∀ k, ∀ t ∈ Ioc (0:ℝ) 1, F k t = ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 :=
    fun k t ht => by simp only [F, integral_Ioo_eq ht.2]
  have hcongr : ∀ k, ∫ t in Ioc (0:ℝ) 1, F k t =
      ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 :=
    fun k => setIntegral_congr_fun measurableSet_Ioc fun t ht => hFeq k t ht
  have hEμ : 0 ≤ Med.Ebar μ Q / μ := by have := hZ.hμ; unfold Med.Ebar; positivity
  have hB : ∀ k ∈ Ioc (1:ℝ) K, ∀ t ∈ Ioc (0:ℝ) 1, F k t ≤ (Med.Ebar μ Q / μ * N1 M M') ^ 2 := by
    intro k hk t ht
    have hk0 : k ≠ 0 := by linarith [hk.1]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖∫ s in t..1, (hd M M' s : ℂ) * jj M M' k s‖ ≤ ∫ s in t..1, Med.Ebar μ Q / μ * (|hd1 M M' s| + |hd M M' s|) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.2 (Eventually.of_forall fun s hs => ?_)
            ((intervalIntegrable_N1 M M' t 1).const_mul _)
          have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.le.trans hs.1.le, hs.2⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |hd M M' s| * ‖jj M M' k s‖ ≤ (|hd1 M M' s| + |hd M M' s|) * (Med.Ebar μ Q / μ) :=
                mul_le_mul (by linarith [abs_nonneg (hd1 M M' s)]) (jj_norm_le hZ hZ' hk0 hs')
                  (norm_nonneg _) (by positivity)
            _ = _ := by ring
      _ ≤ Med.Ebar μ Q / μ * N1 M M' := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ht.1.le ht.2 le_rfl
            (Eventually.of_forall fun s => by positivity) (intervalIntegrable_N1 M M' 0 1)) hEμ
  have hG : ∀ t ∈ Ioc (0:ℝ) 1, ∫ k in Ioc 1 K, F k t ≤ Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2 := by
    intro t ht
    rw [setIntegral_congr_fun measurableSet_Ioc fun k _ => hFeq k t ht]
    exact (planch_Ioc hZ hZ' (continuous_hd M M') (Ioc_subset_Icc_self ht) K).2
  obtain ⟨hi, hb⟩ := fubini_bound hFm (fun k t => by positivity) hB hG
  refine ⟨hi.congr_fun (fun k _ => hcongr k) measurableSet_Ioc, ?_⟩
  simp only [← hcongr]
  exact hb

/-- `|R(k)| ≤ |k|³ (E²/μ)³ ‖h‖_{L¹}²` -/
lemma Rem_le_cubic {k : ℝ} (hk : k ≠ 0) :
    ‖Rem M M' k‖ ≤ |k| ^ 3 * (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2 := by
  have := norm_rem_le hZ.hμ M.hd M.hc1 M.h0 hZ.lb hZ.B_le M'.hd M'.hc1 M'.h0 hZ'.lb hZ'.B_le hk
  exact this

omit hZ hZ' in
lemma measurable_Rem : Measurable (Rem M M') := by
  have hc0 : Measurable fun k : ℝ => ((k, (0:ℝ)) : ℝ × ℝ) := measurable_id.prodMk measurable_const
  have h1 : Measurable fun k : ℝ => imp M'.q k 0 := by
    have := (measurable_imp M'.qc M'.h0).comp hc0
    simpa only [Function.comp_def] using this
  have h2 : Measurable fun k : ℝ => imp M.q k 0 := by
    have := (measurable_imp M.qc M.h0).comp hc0
    simpa only [Function.comp_def] using this
  have hE : Measurable fun p : ℝ × ℝ => (hd M M' p.2 : ℂ) * Ef M.q p.1 p.2 := by
    have hj := measurable_jost M.qc M.h0
    have hj0 : Measurable fun p : ℝ × ℝ => jost M.q p.1 0 := hj.comp (measurable_fst.prodMk measurable_const)
    have hh : Measurable fun p : ℝ × ℝ => (hd M M' p.2 : ℂ) :=
      Complex.measurable_ofReal.comp ((continuous_hd M M').measurable.comp measurable_snd)
    have : Measurable fun p : ℝ × ℝ => (jost M.q p.1 p.2 / jost M.q p.1 0) ^ 2 := (hj.div hj0).pow_const 2
    exact hh.mul this
  have h3 : Measurable fun k => DF M.q (hd M M') k := by
    have := measurable_param_integral_k (F := fun k t => (hd M M' t : ℂ) * Ef M.q k t) hE 0
    have hk : Measurable fun k : ℝ => -(I * (k:ℂ)) := (measurable_const.mul Complex.measurable_ofReal).neg
    exact hk.mul this
  have e : Rem M M' = fun k => (imp M'.q k 0 - imp M.q k 0) - DF M.q (hd M M') k := rfl
  rw [e]
  exact (h1.sub h2).sub h3

/-- the `k`-integrand is integrable on `(0,K]` -/
lemma integrableOn_Rem (K : ℝ) (w : ℝ → ℝ) (hw : Measurable w) (hw1 : ∀ k, 0 ≤ w k ∧ w k ≤ 1) :
    IntegrableOn (fun k => w k * ‖Rem M M' k‖ ^ 2) (Ioc 0 K) := by
  set c := (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2
  have hc : 0 ≤ c := by have := hZ.hμ; positivity
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((hw.mul ((measurable_Rem (M := M) (M' := M')).norm.pow_const 2)).aestronglyMeasurable)
    ((|K| ^ 3 * c) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
  have hk0 : k ≠ 0 := hk.1.ne'
  have hb := Rem_le_cubic hZ hZ' hk0
  have hkK : |k| ≤ |K| := by rw [abs_of_pos hk.1, abs_of_pos (hk.1.trans_le hk.2)]; exact hk.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw1 k).1 (by positivity))]
  calc w k * ‖Rem M M' k‖ ^ 2 ≤ 1 * ‖Rem M M' k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hw1 k).2 (by positivity)
    _ ≤ (|K| ^ 3 * c) ^ 2 := by
        rw [one_mul]
        refine pow_le_pow_left₀ (norm_nonneg _) (hb.trans ?_) 2
        rw [mul_assoc]; gcongr

/-- low frequencies: `∫_0^1 |R|² ≤ (E²/μ)⁶ ‖h‖_{L¹}⁴` -/
lemma rem_int_low :
    ∫ k in Ioc (0:ℝ) 1, ‖Rem M M' k‖ ^ 2 ≤
      ((Med.Ebar μ Q ^ 2 / μ) ^ 3 * (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2) ^ 2 := by
  set c := (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2
  have hc : 0 ≤ c := by have := hZ.hμ; positivity
  calc ∫ k in Ioc (0:ℝ) 1, ‖Rem M M' k‖ ^ 2 ≤ ∫ k in Ioc (0:ℝ) 1, c ^ 2 := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun k hk => ?_
        · have := integrableOn_Rem hZ hZ' 1 (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)
          simpa using this
        · have hb := Rem_le_cubic hZ hZ' hk.1.ne'
          have hk1 : |k| ^ 3 ≤ 1 := by
            rw [abs_of_pos hk.1]; exact pow_le_one₀ hk.1.le hk.2
          refine pow_le_pow_left₀ (norm_nonneg _) (hb.trans ?_) 2
          calc |k| ^ 3 * (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2 = |k| ^ 3 * c := by ring
            _ ≤ 1 * c := by gcongr
            _ = c := one_mul c
    _ = c ^ 2 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp

/-- **large perturbations**: `∫_1^K |R|²/k² ≤ 4E²P ∫h²` -/
lemma rem_int_large {K : ℝ} (hK : 1 ≤ K) :
    ∫ k in Ioc 1 K, ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤
      4 * Med.Ebar μ Q ^ 2 * Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨i1, b1⟩ := planch_Ioc hZ hZ' (continuous_hd M M') h0 K
  obtain ⟨i2, b2⟩ := planch_Ioc hZ hZ (M' := M) (g := hd M M') (continuous_hd M M') h0 K
  set E := Med.Ebar μ Q
  have hE : 0 < E := by unfold E Med.Ebar; positivity
  have hpt : ∀ k ∈ Ioc (1:ℝ) K, ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤
      2 * E ^ 2 * (‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 +
        ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M k s‖ ^ 2) := by
    intro k hk
    have hkp : 0 < k := by linarith [hk.1]
    have hk0 : k ≠ 0 := hkp.ne'
    have habs : |k| = k := abs_of_pos hkp
    have hR : Rem M M' k = udiff M.q M'.q k 0 - DF M.q (hd M M') k := rfl
    have a1 := udiff_le hZ hZ' hk0 h0
    have a2 := DF_le hZ (f := hd M M') hk0
    rw [habs] at a1 a2
    have hRk : ‖Rem M M' k‖ / k ≤ E * ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ +
        E * ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M k s‖ := by
      rw [div_le_iff₀ hkp, hR]
      calc _ ≤ ‖udiff M.q M'.q k 0‖ + ‖DF M.q (hd M M') k‖ := norm_sub_le _ _
        _ ≤ _ := by nlinarith
    have := pow_le_pow_left₀ (by positivity) hRk 2
    rw [div_pow] at this
    refine this.trans ?_
    nlinarith [sq_nonneg (E * ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ -
        E * ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M k s‖)]
  have hRi : IntegrableOn (fun k => 2 * E ^ 2 * (‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 +
        ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M k s‖ ^ 2)) (Ioc 1 K) := (i1.add i2).const_mul _
  calc _ ≤ ∫ k in Ioc 1 K, 2 * E ^ 2 * (‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2 +
        ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M k s‖ ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun k => by positivity) hRi
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
    _ = 2 * E ^ 2 * ((∫ k in Ioc 1 K, ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2) +
        ∫ k in Ioc 1 K, ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M k s‖ ^ 2) := by
        rw [MeasureTheory.integral_const_mul, integral_add i1 i2]
    _ ≤ 2 * E ^ 2 * (Med.Pbar μ Q * (∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2) +
        Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2) := by gcongr
    _ = _ := by ring

/-- **small perturbations**: the `k ≥ 1` part -/
lemma rem_int_small {K : ℝ} (hK : 1 ≤ K) (hs1 : N1 M M' ≤ μ)
    (hs2 : Cu μ Q * N1 M M' ≤ μ / (2 * Med.Ebar μ Q)) :
    ∫ k in Ioc 1 K, ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤ 4 * (
      (Med.Ebar μ Q * (Cu μ Q * N1 M M' / alP μ Q)) ^ 2 * (Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2) +
      Med.Ebar μ Q ^ 2 * (Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, fmain M M' s ^ 2) +
      2 * (Med.Ebar μ Q ^ 2 / μ * Cmid μ Q) ^ 2 * ((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) ^ 2 * 1 +
        (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) *
          (2 * Med.Ebar μ Q ^ 2 * ((Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2) +
            (Med.Ebar μ Q / μ * Crho μ Q * N1 M M') ^ 2))) +
      (2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (Med.Ebar μ Q ^ 2 / μ) / alP μ Q ^ 2 *
        (Cu μ Q * N1 M M')) ^ 2 * Med.Ebar μ Q ^ 2 *
        (Med.Pbar μ Q * ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2)) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨i1, b1⟩ := planch_Ioc hZ hZ' (continuous_hd M M') h0 K
  obtain ⟨i2, b2⟩ := planch_Ioc hZ hZ (M' := M) (continuous_fmain hZ hZ') h0 K
  obtain ⟨i3, b3⟩ := integral_inv_sq_Ioc hK
  obtain ⟨i4, b4⟩ := uw_fubini hZ hZ' hK
  obtain ⟨i5, b5⟩ := St_fubini hZ hZ' (K := K)
  set E := Med.Ebar μ Q
  set L2 := ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2
  have hL2 : 0 ≤ L2 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  set cA := (E * (Cu μ Q * N1 M M' / alP μ Q)) ^ 2
  set cC := 2 * (E ^ 2 / μ * Cmid μ Q) ^ 2
  set cD := (2 * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) * (E ^ 2 / μ) / alP μ Q ^ 2 *
        (Cu μ Q * N1 M M')) ^ 2 * E ^ 2
  have hcC : 0 ≤ cC := by positivity
  set f1 := fun k => ‖∫ s in Ioo 0 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2
  set f2 := fun k => ‖∫ s in Ioo 0 1, (fmain M M' s : ℂ) * jj M M k s‖ ^ 2
  set f4 := fun k => ∫ t in Ioc (0:ℝ) 1, ‖uw M M' k t‖ ^ 2
  set f5 := fun k => ∫ t in Ioc (0:ℝ) 1, ‖∫ s in Ioo t 1, (hd M M' s : ℂ) * jj M M' k s‖ ^ 2
  have hpt : ∀ k ∈ Ioc (1:ℝ) K, ‖Rem M M' k‖ ^ 2 / k ^ 2 ≤
      4 * (cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k) + cD * f5 k) := by
    intro k hk
    have := rem_pt_small hZ hZ' hk.1.le hs1 hs2
    simp only [f1, f2, f4, f5, cA, cC, cD, L2, E]
    convert this using 4
    ring
  have hRi : IntegrableOn (fun k => 4 * (cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k) +
      cD * f5 k)) (Ioc 1 K) :=
    ((((i1.const_mul cA).add (i2.const_mul _)).add (((i3.const_mul _).add (i4.const_mul _)).const_mul _)).add
      (i5.const_mul _)).const_mul _
  have hf5 : 0 ≤ ∫ k in Ioc 1 K, f5 k := setIntegral_nonneg measurableSet_Ioc fun k _ =>
    setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity
  have hf4 : 0 ≤ ∫ k in Ioc 1 K, f4 k := setIntegral_nonneg measurableSet_Ioc fun k _ =>
    setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity
  have hL2o : ∫ s in Ioo (0:ℝ) 1, hd M M' s ^ 2 = L2 := (integral_Ioc_eq_integral_Ioo).symm
  calc ∫ k in Ioc 1 K, ‖Rem M M' k‖ ^ 2 / k ^ 2
      ≤ ∫ k in Ioc 1 K, 4 * (cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k) + cD * f5 k) :=
        integral_mono_of_nonneg (Eventually.of_forall fun k => by positivity) hRi
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
    _ = 4 * (cA * (∫ k in Ioc 1 K, f1 k) + E ^ 2 * (∫ k in Ioc 1 K, f2 k) +
          cC * (L2 ^ 2 * (∫ k in Ioc 1 K, 1 / k ^ 2) + L2 * ∫ k in Ioc 1 K, f4 k) +
          cD * ∫ k in Ioc 1 K, f5 k) := by
        have j1 := i1.const_mul cA
        have j2 := i2.const_mul (E ^ 2)
        have j3 := i3.const_mul (L2 ^ 2)
        have j4 := i4.const_mul L2
        have j5 := i5.const_mul cD
        have j34 := (j3.add j4).const_mul cC
        have e1 : ∫ k in Ioc 1 K, (cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k) + cD * f5 k) =
            (∫ k in Ioc 1 K, (cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k))) +
              ∫ k in Ioc 1 K, cD * f5 k :=
          integral_add (f := fun k => cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k))
            (g := fun k => cD * f5 k) ((j1.add j2).add j34) j5
        have e2 : ∫ k in Ioc 1 K, (cA * f1 k + E ^ 2 * f2 k + cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k)) =
            (∫ k in Ioc 1 K, (cA * f1 k + E ^ 2 * f2 k)) + ∫ k in Ioc 1 K, cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k) :=
          integral_add (f := fun k => cA * f1 k + E ^ 2 * f2 k)
            (g := fun k => cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k)) (j1.add j2) j34
        have e3 : ∫ k in Ioc 1 K, (cA * f1 k + E ^ 2 * f2 k) =
            (∫ k in Ioc 1 K, cA * f1 k) + ∫ k in Ioc 1 K, E ^ 2 * f2 k :=
          integral_add (f := fun k => cA * f1 k) (g := fun k => E ^ 2 * f2 k) j1 j2
        have e4 : ∫ k in Ioc 1 K, cC * (L2 ^ 2 * (1 / k ^ 2) + L2 * f4 k) =
            cC * ((∫ k in Ioc 1 K, L2 ^ 2 * (1 / k ^ 2)) + ∫ k in Ioc 1 K, L2 * f4 k) := by
          rw [MeasureTheory.integral_const_mul]
          congr 1
          exact integral_add (f := fun k => L2 ^ 2 * (1 / k ^ 2)) (g := fun k => L2 * f4 k) j3 j4
        rw [MeasureTheory.integral_const_mul, e1, e2, e3, e4, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ _ := by
        rw [hL2o] at b1 b5 ⊢
        have hcA : 0 ≤ cA := by positivity
        have hcD : 0 ≤ cD := by positivity
        have hE2 : 0 ≤ E ^ 2 := by positivity
        gcongr

omit hZ hZ' in
lemma intervalIntegral_eq_Ioc' (f : ℝ → ℝ) : ∫ x in (0:ℝ)..1, f x = ∫ x in Ioc (0:ℝ) 1, f x :=
  intervalIntegral.integral_of_le zero_le_one

omit hZ hZ' in
/-- `N₁² ≤ 2(‖h‖² + ‖h'‖²)` -/
lemma N1_sq_le : N1 M M' ^ 2 ≤
    2 * ((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) + ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2) := by
  have hvol : volume (Ioc (0:ℝ) 1) ≤ 1 := by simp
  have ha : Continuous fun x => hd M M' x ^ 2 := (continuous_hd M M').pow 2
  have hb : Continuous fun x => hd1 M M' x ^ 2 := (continuous_hd1 M M').pow 2
  have hc : Continuous fun x => |hd1 M M' x| + |hd M M' x| :=
    (continuous_hd1 M M').abs.add (continuous_hd M M').abs
  rw [N1, intervalIntegral_eq_Ioc']
  refine (sq_setIntegral_le measurableSet_Ioc hvol hc.integrableOn_Ioc (hc.pow 2).integrableOn_Ioc).trans ?_
  have e : (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) + ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2 =
      ∫ x in Ioc (0:ℝ) 1, (hd M M' x ^ 2 + hd1 M M' x ^ 2) :=
    (MeasureTheory.integral_add (f := fun x => hd M M' x ^ 2) (g := fun x => hd1 M M' x ^ 2)
      ha.integrableOn_Ioc hb.integrableOn_Ioc).symm
  have e2 : 2 * ∫ x in Ioc (0:ℝ) 1, (hd M M' x ^ 2 + hd1 M M' x ^ 2) =
      ∫ x in Ioc (0:ℝ) 1, 2 * (hd M M' x ^ 2 + hd1 M M' x ^ 2) :=
    (MeasureTheory.integral_const_mul (2:ℝ) (fun x => hd M M' x ^ 2 + hd1 M M' x ^ 2)).symm
  rw [e, e2]
  refine setIntegral_mono_on (hc.pow 2).integrableOn_Ioc
    ((ha.add hb).integrableOn_Ioc.const_mul _) measurableSet_Ioc fun x _ => ?_
  have := sq_nonneg (|hd1 M M' x| - |hd M M' x|)
  rw [← sq_abs (hd M M' x), ← sq_abs (hd1 M M' x)]
  nlinarith

omit hZ hZ' in
lemma L1_sq_le : (∫ t in (0:ℝ)..1, |hd M M' t|) ^ 2 ≤ ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2 := by
  have hvol : volume (Ioc (0:ℝ) 1) ≤ 1 := by simp
  have hc := (continuous_hd M M').abs
  rw [intervalIntegral_eq_Ioc']
  have := sq_setIntegral_le measurableSet_Ioc hvol hc.integrableOn_Ioc (hc.pow 2).integrableOn_Ioc
  simpa only [sq_abs] using this

omit hZ hZ' in
lemma L1_le_N1 : ∫ t in (0:ℝ)..1, |hd M M' t| ≤ N1 M M' := by
  rw [N1]
  exact intervalIntegral.integral_mono_on zero_le_one ((continuous_hd M M').abs.intervalIntegrable _ _)
    (intervalIntegrable_N1 M M' 0 1) fun x _ => by linarith [abs_nonneg (hd1 M M' x)]

/-- `|f| ≤ C_f N₁ |h|` -/
lemma fmain_sq_le :
    ∫ s in Ioo (0:ℝ) 1, fmain M M' s ^ 2 ≤
      (Med.Nbar Q / (μ * Real.sqrt μ) * N1 M M') ^ 2 * ∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hZ.hμ
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hZ.hμ.le
  have hN := Med.Nbar_pos hZ.hQ
  refine setIntegral_mono_on ((continuous_fmain hZ hZ').pow 2).integrableOn_Ioc
    (((continuous_hd M M').pow 2).integrableOn_Ioc.const_mul _) measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
  have hS := Sg_ge hZ hZ' x
  have hSl := Sg_le hZ hZ' x
  have hν := M.nu_pos x
  have hν' := M'.nu_pos x
  have hνl := hZ.nu_le x
  have hν2 : nu M.q x ^ 2 = 1 + M.q x := by rw [M.nu_eq_w2, ← pow_mul]; exact M.w_pow4 x
  have hν2' : nu M'.q x ^ 2 = 1 + M'.q x := by rw [M'.nu_eq_w2, ← pow_mul]; exact M'.w_pow4 x
  have hSp : 0 < Sg M M' x := by linarith
  -- `1 - 4ν²/Σ² = h (Σ + 2ν)/Σ³`
  have e : 1 - 4 * nu M.q x ^ 2 / Sg M M' x ^ 2 = hd M M' x * (Sg M M' x + 2 * nu M.q x) / Sg M M' x ^ 3 := by
    simp only [Sg, hd] at hSp ⊢
    field_simp
    nlinarith [hν2, hν2']
  have hhd := abs_hd_le_N1 (M := M) (M' := M') hx'
  have hfac : |1 - 4 * nu M.q x ^ 2 / Sg M M' x ^ 2| ≤ Med.Nbar Q / (μ * Real.sqrt μ) * N1 M M' := by
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Sg M M' x + 2 * nu M.q x),
      abs_of_pos (by positivity : 0 < Sg M M' x ^ 3), div_le_iff₀ (by positivity)]
    have h8 : 8 * (μ * Real.sqrt μ) ≤ Sg M M' x ^ 3 := by
      have : (2 * Real.sqrt μ) ^ 3 ≤ Sg M M' x ^ 3 := pow_le_pow_left₀ (by positivity) hS 3
      nlinarith
    have hS2 : Sg M M' x + 2 * nu M.q x ≤ 4 * Med.Nbar Q := by linarith
    calc |hd M M' x| * (Sg M M' x + 2 * nu M.q x) ≤ N1 M M' * (4 * Med.Nbar Q) :=
          mul_le_mul hhd hS2 (by positivity) N1_nonneg
      _ = Med.Nbar Q / (μ * Real.sqrt μ) * N1 M M' * (4 * (μ * Real.sqrt μ)) := by
          have : μ * Real.sqrt μ ≠ 0 := (mul_pos hZ.hμ hsμ).ne'
          have : μ ≠ 0 := hZ.hμ.ne'
          field_simp
      _ ≤ _ := by
          have : 0 ≤ Med.Nbar Q / (μ * Real.sqrt μ) * N1 M M' :=
            mul_nonneg (by have := hZ.hμ; positivity) N1_nonneg
          have := mul_pos hZ.hμ hsμ
          gcongr; linarith
  simp only [fmain]
  rw [mul_pow]
  rw [← sq_abs (1 - _)]
  gcongr

/-- `∫g₀² ≤ C_g(‖h'‖² + ‖h‖²)` -/
lemma g0_sq_le :
    ∫ s in Ioo (0:ℝ) 1, g0 M M' s ^ 2 ≤
      2 * ((1 / (2 * Real.sqrt μ)) ^ 2 + (Q / (4 * μ * Real.sqrt μ)) ^ 2) *
        ((∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) + ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2) := by
  rw [← integral_Ioc_eq_integral_Ioo]
  have ha : Continuous fun x => hd M M' x ^ 2 := (continuous_hd M M').pow 2
  have hb : Continuous fun x => hd1 M M' x ^ 2 := (continuous_hd1 M M').pow 2
  have e : (∫ x in Ioc (0:ℝ) 1, hd M M' x ^ 2) + ∫ x in Ioc (0:ℝ) 1, hd1 M M' x ^ 2 =
      ∫ x in Ioc (0:ℝ) 1, (hd M M' x ^ 2 + hd1 M M' x ^ 2) :=
    (MeasureTheory.integral_add (f := fun x => hd M M' x ^ 2) (g := fun x => hd1 M M' x ^ 2)
      ha.integrableOn_Ioc hb.integrableOn_Ioc).symm
  rw [e, ← MeasureTheory.integral_const_mul]
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hZ.hμ
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hZ.hμ.le
  refine setIntegral_mono_on ((continuous_g0 hZ hZ').pow 2).integrableOn_Ioc
    ((ha.add hb).integrableOn_Ioc.const_mul _) measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
  have hS := Sg_ge hZ hZ' x
  have hSp : 0 < Sg M M' x := by linarith
  have hS' := Sg'_le hZ hZ' hx'
  set a := 1 / (2 * Real.sqrt μ)
  set b := Q / (4 * μ * Real.sqrt μ)
  have hg : |g0 M M' x| ≤ a * |hd1 M M' x| + b * |hd M M' x| := by
    have e : g0 M M' x = hd1 M M' x / Sg M M' x - hd M M' x * Sg' M M' x / Sg M M' x ^ 2 := by
      simp only [g0]; field_simp
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hSp, div_le_iff₀ hSp]
      calc |hd1 M M' x| = a * |hd1 M M' x| * (2 * Real.sqrt μ) := by simp only [a]; field_simp
        _ ≤ _ := by gcongr
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Sg M M' x ^ 2),
        div_le_iff₀ (by positivity)]
      have h4 : 4 * μ ≤ Sg M M' x ^ 2 := by nlinarith
      calc |hd M M' x| * |Sg' M M' x| ≤ |hd M M' x| * (Q / Real.sqrt μ) :=
            mul_le_mul_of_nonneg_left hS' (abs_nonneg _)
        _ = b * |hd M M' x| * (4 * μ) := by
            have : μ ≠ 0 := hZ.hμ.ne'
            simp only [b]; field_simp
        _ ≤ _ := by
            have : 0 ≤ b := div_nonneg hZ.hQ (by have := hZ.hμ; positivity)
            gcongr
  have h2 : g0 M M' x ^ 2 ≤ (a * |hd1 M M' x| + b * |hd M M' x|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  refine h2.trans ?_
  have := sq_nonneg (a * |hd1 M M' x| - b * |hd M M' x|)
  have := sq_nonneg (b * |hd1 M M' x| - a * |hd M M' x|)
  rw [← sq_abs (hd M M' x), ← sq_abs (hd1 M M' x)]
  nlinarith [sq_nonneg a, sq_nonneg b, abs_nonneg (hd M M' x), abs_nonneg (hd1 M M' x)]

end PaperVerify.RLM
