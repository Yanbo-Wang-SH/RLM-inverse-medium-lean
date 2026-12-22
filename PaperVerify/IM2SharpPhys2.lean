import PaperVerify.IM2SharpPhys1

/-! # thm:sharp — two media: the hypotheses of `sharp_core`, uniformly on the class

* `psi2_sub_le`: `|ψψ̃ - e^{2ikr}| ≤ C/k` (from `|m - 1| ≤ C/k`, lem:jost);
* `continuous_Dtw`, `continuousOn_Udat`: continuity in `k`;
* `band_le`: `∫_1^K |D|² ≤ (E/μ)² ∫_1^K |Udat|²/k²` (uniform bound on the factors at zero). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.RLM.Med (Abar Nbar Cmbar Ebar)
open PaperVerify.TransOp (mt)

lemma norm_cexpI (k s : ℝ) : ‖cexp (I * k * s)‖ = 1 := by
  rw [show I * (k:ℂ) * (s:ℂ) = ((k * s : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma norm_cexp2I (k s : ℝ) : ‖cexp (2 * I * k * s)‖ = 1 := by
  rw [show 2 * I * (k:ℂ) * (s:ℂ) = ((2 * k * s : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma norm_psi0 (N : Med) (k : ℝ) : ‖N.psi k 0‖ = ‖jost N.q k 0‖ := by
  rw [N.Psi_zero, norm_mul, show -(I * (k:ℂ) * (1 - N.T1)) = ((-(k * (1 - N.T1)) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma psi0_eq_mtT (N : Med) {T : ℝ} (hT : N.T1 ≤ T) {k : ℝ} (hk : k ≠ 0) :
    N.psi k 0 = mt N.Vg T k 0 := by
  rw [N.psi_eq_e_mfun, N.mfun_eq_mt_of_le hT hk ⟨le_rfl, N.T1_pos.le⟩]; simp

variable (M M' : Med)

/-- `|ψ(τ)ψ̃(τ̃) - e^{2ikr}| ≤ C/k` for `k ≥ 1` -/
lemma psi2_sub_le {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {T : ℝ} (hT : M.T1 ≤ T)
    (hT' : M'.T1 ≤ T) {k : ℝ} (hk : 1 ≤ k) {s : ℝ} (hs : s ∈ Ioc 0 (meanClock M M').S) :
    ‖psi2 M M' T k s - cexp (2 * I * k * s)‖ ≤
      Nbar Q * (Abar μ Q * Cmbar μ Q) * (Cmbar μ Q + 1) / k := by
  have hk0 : 0 < k := by linarith
  have ha := ta_mem M M' ⟨hs.1.le, hs.2⟩
  have hb := tb_mem M M' ⟨hs.1.le, hs.2⟩
  rw [psi2_eq M M' hT hT' hk0.ne' hs, M.psi_eq_e_mfun, M'.psi_eq_e_mfun]
  have h2 : ((ta M M' s : ℝ) : ℂ) + ((tb M M' s : ℝ) : ℂ) = 2 * (s : ℂ) := by
    have h3 : ta M M' s + tb M M' s = 2 * s := by linarith [ta_add_tb M M' s]
    exact_mod_cast h3
  have hE : cexp (I * k * ta M M' s) * cexp (I * k * tb M M' s) = cexp (2 * I * k * s) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (I * k) * h2
  have e : cexp (I * k * ta M M' s) * M.mfun k (ta M M' s) *
      (cexp (I * k * tb M M' s) * M'.mfun k (tb M M' s)) - cexp (2 * I * k * s) =
      cexp (2 * I * k * s) * ((M.mfun k (ta M M' s) - 1) * M'.mfun k (tb M M' s) +
        (M'.mfun k (tb M M' s) - 1)) := by
    rw [← hE]; ring
  rw [e, norm_mul, norm_cexp2I, one_mul]
  have h1 := mfun_sub_one_le hZ hk0.ne' ha
  have h1' := mfun_sub_one_le hZ' hk0.ne' hb
  have hm' := hZ'.mfun_le k hk0.ne' _ hb
  rw [abs_of_pos hk0] at h1 h1'
  have hc1 : 0 ≤ Nbar Q * (Abar μ Q * Cmbar μ Q) / k := (norm_nonneg _).trans h1
  calc ‖(M.mfun k (ta M M' s) - 1) * M'.mfun k (tb M M' s) + (M'.mfun k (tb M M' s) - 1)‖
      ≤ ‖M.mfun k (ta M M' s) - 1‖ * ‖M'.mfun k (tb M M' s)‖ + ‖M'.mfun k (tb M M' s) - 1‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ Nbar Q * (Abar μ Q * Cmbar μ Q) / k * Cmbar μ Q + Nbar Q * (Abar μ Q * Cmbar μ Q) / k :=
        add_le_add (mul_le_mul h1 hm' (norm_nonneg _) hc1) h1'
    _ = _ := by ring

lemma continuous_gpsi {h : ℝ → ℝ} (hh : Continuous h) (k : ℝ) :
    Continuous fun s => (gtw M M' h s : ℂ) * (M.psi k (ta M M' s) * M'.psi k (tb M M' s)) :=
  (Complex.continuous_ofReal.comp (gtw_continuous M M' hh)).mul
    (((M.continuous_psi k).comp (ta_continuous M M')).mul
      ((M'.continuous_psi k).comp (tb_continuous M M')))

lemma integrableOn_gpsi2 {T : ℝ} (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) {h : ℝ → ℝ}
    (hh : Continuous h) {k : ℝ} (hk : k ≠ 0) :
    IntegrableOn (fun s => (gtw M M' h s : ℂ) * psi2 M M' T k s) (Ioc 0 (meanClock M M').S) :=
  IntegrableOn.congr_fun (continuous_gpsi M M' hh k).integrableOn_Ioc
    (fun s hs => by simp only [psi2_eq M M' hT hT' hk hs]) measurableSet_Ioc

lemma measurable_psi2 {A T : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t, |M.Vg t| ≤ A)
    (hA' : ∀ t, |M'.Vg t| ≤ A) (k : ℝ) : Measurable (psi2 M M' T k) := by
  have hta := (ta_continuous M M').measurable
  have htb := (tb_continuous M M').measurable
  have m1 : Measurable fun s => mt M.Vg T k (ta M M' s) :=
    (PaperVerify.TransOp.measurable_mt hA0 M.Vg_measurable hA k).comp hta
  have m2 : Measurable fun s => mt M'.Vg T k (tb M M' s) :=
    (PaperVerify.TransOp.measurable_mt hA0 M'.Vg_measurable hA' k).comp htb
  have e1 : Measurable fun s : ℝ => cexp (I * k * ta M M' s) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (ta_continuous M M')))).measurable
  have e2 : Measurable fun s : ℝ => cexp (I * k * tb M M' s) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (tb_continuous M M')))).measurable
  have e3 : Measurable fun s : ℝ => cexp (2 * I * k * s) :=
    (by fun_prop : Continuous fun s : ℝ => cexp (2 * I * k * s)).measurable
  have hP : Measurable fun s => (cexp (I * k * ta M M' s) * mt M.Vg T k (ta M M' s)) *
      (cexp (I * k * tb M M' s) * mt M'.Vg T k (tb M M' s)) - cexp (2 * I * k * s) :=
    ((e1.mul m1).mul (e2.mul m2)).sub e3
  have hI := e3.add (hP.indicator (measurableSet_Ioc (a := 0) (b := (meanClock M M').S)))
  have e : psi2 M M' T k = fun s : ℝ => cexp (2 * I * k * s) +
      (Ioc 0 (meanClock M M').S).indicator (fun s =>
        (cexp (I * k * ta M M' s) * mt M.Vg T k (ta M M' s)) *
          (cexp (I * k * tb M M' s) * mt M'.Vg T k (tb M M' s)) - cexp (2 * I * k * s)) s := by
    funext s; rw [psi2]
  rw [e]; exact hI

/-- continuity in `k` of the transformed data -/
lemma continuous_Dtw {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {T : ℝ} (hT : M.T1 ≤ T)
    (hT' : M'.T1 ≤ T) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous fun k : ℝ =>
      ∫ s in Ioc 0 (meanClock M M').S, (gtw M M' h s : ℂ) * psi2 M M' T k s := by
  have hA0 := hZ.Abar_nonneg
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (meanClock M M').S)).exists_bound_of_continuousOn
    (gtw_continuous M M' hh).continuousOn
  set Mt := 1 + (T - 0) * (Abar μ Q * (T - 0) * Real.exp (Abar μ Q * (T - 0) ^ 2))
  refine MeasureTheory.continuous_of_dominated (bound := fun _ => G * (Mt * Mt)) (fun k => ?_)
    (fun k => (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_) (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
  · exact ((Complex.measurable_ofReal.comp (gtw_continuous M M' hh).measurable).mul
      (measurable_psi2 M M' hA0 hZ.Vg_le hZ'.Vg_le k)).aestronglyMeasurable
  · have ha := ta_mem M M' ⟨hs.1.le, hs.2⟩
    have hb := tb_mem M M' ⟨hs.1.le, hs.2⟩
    have h1 := PaperVerify.TransOp.norm_mt_le (T := T) hA0 M.Vg_measurable hZ.Vg_le k
      (a := 0) (τ := ta M M' s) ⟨ha.1, ha.2.trans hT⟩
    have h1' := PaperVerify.TransOp.norm_mt_le (T := T) hA0 M'.Vg_measurable hZ'.Vg_le k
      (a := 0) (τ := tb M M' s) ⟨hb.1, hb.2.trans hT'⟩
    rw [psi2_of_mem M M' hs, norm_mul, norm_mul, norm_mul, norm_mul, norm_cexpI, norm_cexpI,
      one_mul, one_mul, Complex.norm_real]
    exact mul_le_mul (hG s ⟨hs.1.le, hs.2⟩)
      (mul_le_mul h1 h1' (norm_nonneg _) ((norm_nonneg _).trans h1)) (by positivity)
      ((norm_nonneg _).trans (hG s ⟨hs.1.le, hs.2⟩))
  · have ha := ta_mem M M' ⟨hs.1.le, hs.2⟩
    have hb := tb_mem M M' ⟨hs.1.le, hs.2⟩
    have e : (fun k : ℝ => (gtw M M' h s : ℂ) * psi2 M M' T k s) = fun k : ℝ =>
        (gtw M M' h s : ℂ) * ((cexp (I * k * ta M M' s) * mt M.Vg T k (ta M M' s)) *
          (cexp (I * k * tb M M' s) * mt M'.Vg T k (tb M M' s))) := by
      funext k; rw [psi2_of_mem M M' hs]
    rw [e]
    exact continuous_const.mul
      (((by fun_prop : Continuous fun k : ℝ => cexp (I * k * ta M M' s)).mul
        (PaperVerify.TransOp.continuous_mt_k hA0 M.Vg_measurable hZ.Vg_le (ha.2.trans hT))).mul
      ((by fun_prop : Continuous fun k : ℝ => cexp (I * k * tb M M' s)).mul
        (PaperVerify.TransOp.continuous_mt_k hA0 M'.Vg_measurable hZ'.Vg_le (hb.2.trans hT'))))

lemma Udat_eq_Dtw {T : ℝ} (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) {h : ℝ → ℝ} (hh : Continuous h)
    {k : ℝ} (hk : k ≠ 0) :
    Udat M.q M'.q h k = -(I * k) / (mt M.Vg T k 0 * mt M'.Vg T k 0) *
      ∫ s in Ioc 0 (meanClock M M').S, (gtw M M' h s : ℂ) * psi2 M M' T k s := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hp0 := M.psi0_ne hk
  have hp0' := M'.psi0_ne hk
  rw [D_eq_Udat M M' hT hT' hh hk, ← psi0_eq_mtT M hT hk, ← psi0_eq_mtT M' hT' hk]
  field_simp

lemma continuousOn_Udat {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {h : ℝ → ℝ}
    (hh : Continuous h) : ContinuousOn (fun k => Udat M.q M'.q h k) (Ioi 0) := by
  have hA0 := hZ.Abar_nonneg
  have hT := hZ.T1_le
  have hT' := hZ'.T1_le
  have hT0 : (0:ℝ) ≤ Nbar Q := M.T1_pos.le.trans hT
  have hm := PaperVerify.TransOp.continuous_mt_k hA0 M.Vg_measurable hZ.Vg_le (T := Nbar Q) hT0
  have hm' := PaperVerify.TransOp.continuous_mt_k hA0 M'.Vg_measurable hZ'.Vg_le (T := Nbar Q) hT0
  have hc : ContinuousOn (fun k : ℝ => -(I * k) / (mt M.Vg (Nbar Q) k 0 * mt M'.Vg (Nbar Q) k 0) *
      ∫ s in Ioc 0 (meanClock M M').S, (gtw M M' h s : ℂ) * psi2 M M' (Nbar Q) k s) (Ioi 0) := by
    refine (((by fun_prop : Continuous fun k : ℝ => -(I * k)).continuousOn).div
      (hm.mul hm').continuousOn fun k hk => ?_).mul
      (continuous_Dtw M M' hZ hZ' hT hT' hh).continuousOn
    have hk0 : k ≠ 0 := ne_of_gt hk
    show mt M.Vg (Nbar Q) k 0 * mt M'.Vg (Nbar Q) k 0 ≠ 0
    rw [← psi0_eq_mtT M hT hk0, ← psi0_eq_mtT M' hT' hk0]
    exact mul_ne_zero (M.psi0_ne hk0) (M'.psi0_ne hk0)
  exact hc.congr fun k hk => Udat_eq_Dtw M M' hT hT' hh (ne_of_gt hk)

/-- the band part: `∫_1^K |D|² ≤ (E/μ)² ∫_1^K |Udat|²/k²` -/
lemma band_le {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {h : ℝ → ℝ} (hh : Continuous h)
    {K : ℝ} (hK : 1 ≤ K) :
    ∫ k in (1:ℝ)..K, ‖∫ s in Ioc 0 (meanClock M M').S,
        (gtw M M' h s : ℂ) * psi2 M M' (Nbar Q) k s‖ ^ 2 ≤
      (Ebar μ Q / μ) ^ 2 * ∫ k in (1:ℝ)..K, ‖Udat M.q M'.q h k‖ ^ 2 / k ^ 2 := by
  have hT := hZ.T1_le
  have hT' := hZ'.T1_le
  have hμ := hZ.hμ
  have hE : 0 < Ebar μ Q := by unfold Ebar; positivity
  rw [← intervalIntegral.integral_const_mul]
  have hcont : ContinuousOn (fun k : ℝ => (Ebar μ Q / μ) ^ 2 *
      (‖Udat M.q M'.q h k‖ ^ 2 / k ^ 2)) (uIcc 1 K) := by
    rw [uIcc_of_le hK]
    refine continuousOn_const.mul ((((continuousOn_Udat M M' hZ hZ' hh).mono fun k hk =>
      (show (0:ℝ) < k by linarith [hk.1])).norm.pow 2).div
      (continuousOn_pow 2) fun k hk => pow_ne_zero 2 (show (0:ℝ) < k by linarith [hk.1]).ne')
  have hcont2 : ContinuousOn (fun k : ℝ => ‖∫ s in Ioc 0 (meanClock M M').S,
      (gtw M M' h s : ℂ) * psi2 M M' (Nbar Q) k s‖ ^ 2) (uIcc 1 K) :=
    ((continuous_Dtw M M' hZ hZ' hT hT' hh).norm.pow 2).continuousOn
  refine intervalIntegral.integral_mono_on hK hcont2.intervalIntegrable hcont.intervalIntegrable
    fun k hk => ?_
  have hk0 : 0 < k := by linarith [hk.1]
  have hp : ‖M.psi k 0‖ * ‖M'.psi k 0‖ ≤ Ebar μ Q / μ := by
    rw [norm_psi0, norm_psi0]
    have h1 := M.jost_le hZ hk0.ne' (x := 0) ⟨le_rfl, zero_le_one⟩
    have h1' := M'.jost_le hZ' hk0.ne' (x := 0) ⟨le_rfl, zero_le_one⟩
    calc ‖jost M.q k 0‖ * ‖jost M'.q k 0‖
        ≤ Real.sqrt (Ebar μ Q / μ) * Real.sqrt (Ebar μ Q / μ) :=
          mul_le_mul h1 h1' (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Ebar μ Q / μ := Real.mul_self_sqrt (by positivity)
  rw [D_eq_Udat M M' hT hT' hh hk0.ne', norm_div, norm_mul, norm_mul, norm_neg, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0, div_pow, mul_pow]
  have h2 : (‖M.psi k 0‖ * ‖M'.psi k 0‖) ^ 2 ≤ (Ebar μ Q / μ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  calc (‖M.psi k 0‖ * ‖M'.psi k 0‖) ^ 2 * ‖Udat M.q M'.q h k‖ ^ 2 / k ^ 2
      ≤ (Ebar μ Q / μ) ^ 2 * ‖Udat M.q M'.q h k‖ ^ 2 / k ^ 2 := by gcongr
    _ = _ := by ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.psi2_sub_le
#print axioms PaperVerify.IM2.band_le
