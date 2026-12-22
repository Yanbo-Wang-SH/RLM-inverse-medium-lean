import PaperVerify.IM2Clock
import PaperVerify.IM2Prod
import PaperVerify.RLMPlanchPhys

/-! # thm:global / thm:sharp — two media: data, mean travel time, `|m - 1| ≤ C/k`

* `Udat q r h k = -ik ∫₀¹ h φ φ̃ / (φ(0) φ̃(0))`: with `r = q` it is `DF(q)h` (lem:lin), with
  `h = r - q` it is `F(r) - F(q)` (lem:Rexact (b)).  thm:sharp is proved once for `Udat`.
* `meanClock M M'`: the speed `(ν + ν̃)/2`, whose travel time is `(τ + τ̃)/2`.
* `mfun_sub_one_le`: `|m(τ,k) - 1| ≤ C/|k|` uniformly on the class (lem:jost). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.RLM.Med (Abar Nbar Cmbar)

/-- **lem:jost**: `|m - 1| ≤ C/|k|`, uniformly on the class. -/
lemma mfun_sub_one_le {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {s : ℝ}
    (hs : s ∈ Icc 0 M.T1) : ‖M.mfun k s - 1‖ ≤ Nbar Q * (Abar μ Q * Cmbar μ Q) / |k| := by
  have hk0 : 0 < |k| := abs_pos.2 hk
  have hkne : |k| ≠ 0 := hk0.ne'
  have hA0 : 0 ≤ Abar μ Q := hZ.Abar_nonneg
  have hCm0 : 0 ≤ Cmbar μ Q := (norm_nonneg _).trans (hZ.mfun_le k hk s hs)
  rw [M.mfun_jost hk hs, add_sub_cancel_left]
  have hb : ∀ σ ∈ Ioc s M.T1, ‖(cexp (2 * I * k * (σ - s)) - 1) / (2 * I * k) * (M.Vg σ : ℂ) *
      M.mfun k σ‖ ≤ Abar μ Q * Cmbar μ Q / |k| := by
    intro σ hσ
    have hσ' : σ ∈ Icc 0 M.T1 := ⟨hs.1.trans hσ.1.le, hσ.2⟩
    have h1 : ‖cexp (2 * I * k * (σ - s)) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, show 2 * I * (k:ℂ) * ((σ:ℂ) - s) = ((2 * k * (σ - s) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h2 : ‖(2 * I * (k:ℂ))‖ = 2 * |k| := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; simp
    rw [norm_mul, norm_mul, norm_div, h2, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖cexp (2 * I * k * (σ - s)) - 1‖ / (2 * |k|) ≤ 1 / |k| := by
      rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
    calc ‖cexp (2 * I * k * (σ - s)) - 1‖ / (2 * |k|) * |M.Vg σ| * ‖M.mfun k σ‖
        ≤ 1 / |k| * Abar μ Q * Cmbar μ Q :=
          mul_le_mul (mul_le_mul h3 (hZ.Vg_le σ) (abs_nonneg _) (by positivity))
            (hZ.mfun_le k hk σ hσ') (norm_nonneg _) (mul_nonneg (by positivity) hA0)
      _ = Abar μ Q * Cmbar μ Q / |k| := by ring
  calc ‖∫ σ in Ioc s M.T1, (cexp (2 * I * k * (σ - s)) - 1) / (2 * I * k) * (M.Vg σ : ℂ) *
        M.mfun k σ‖ ≤ ∫ σ in Ioc s M.T1, Abar μ Q * Cmbar μ Q / |k| :=
        norm_integral_le_of_norm_le (integrableOn_const measure_Ioc_lt_top.ne)
          ((ae_restrict_mem measurableSet_Ioc).mono hb)
    _ = Abar μ Q * Cmbar μ Q / |k| * (M.T1 - s) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hs.2, smul_eq_mul, mul_comm]
    _ ≤ Abar μ Q * Cmbar μ Q / |k| * Nbar Q := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hA0 hCm0) hk0.le)
        linarith [hs.1, hZ.T1_le]
    _ = _ := by ring

/-- the mean speed `(ν + ν̃)/2` -/
noncomputable def meanClock (M M' : Med) : Clock where
  ρ := fun x => (nu M.q x + nu M'.q x) / 2
  hc := (M.nu_cont.add M'.nu_cont).div_const 2
  hpos := fun x => div_pos (add_pos (M.nu_pos x) (M'.nu_pos x)) two_pos
  h1 := fun x hx => by
    show (nu M.q x + nu M'.q x) / 2 = 1
    rw [M.nu_eq_one hx, M'.nu_eq_one hx]; norm_num

lemma meanClock_ρ (M M' : Med) (x : ℝ) : (meanClock M M').ρ x = (nu M.q x + nu M'.q x) / 2 := rfl

/-- the mean travel time is `(τ + τ̃)/2` -/
lemma meanClock_r (M M' : Med) (x : ℝ) : (meanClock M M').r x = (M.tau x + M'.tau x) / 2 := by
  simp only [Clock.r, meanClock_ρ, Med.tau]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (M.nu_cont.intervalIntegrable _ _) (M'.nu_cont.intervalIntegrable _ _)]

/-- `-ik ∫₀¹ h φ φ̃ / (φ(0) φ̃(0))` -/
noncomputable def Udat (q r h : ℝ → ℝ) (k : ℝ) : ℂ :=
  -(I * k) * (∫ t in (0:ℝ)..1, (h t : ℂ) * (jost q k t * jost r k t)) / (jost q k 0 * jost r k 0)

/-- **lem:lin**: `DF(q)h` is `Udat` with both media equal. -/
lemma DF_eq_Udat (q h : ℝ → ℝ) (k : ℝ) : DF q h k = Udat q q h k := by
  simp only [DF, Udat, Ef]
  rw [mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- **lem:Rexact (b)**: `F(q̃) - F(q)` is `Udat` with `h = q̃ - q`. -/
lemma Fdat_sub_eq_Udat {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {k : ℝ}
    (hk : k ≠ 0) :
    Fdat M'.q k - Fdat M.q k = Udat M.q M'.q (fun t => M'.q t - M.q t) k := by
  have h := udiff_repr hZ.hμ M.hd M.hc1 M.h0 hZ.lb M'.hd M'.hc1 M'.h0 hZ'.lb hk 0
  have h0 := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk 0
  have h0' := jost_ne_zero M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ hk 0
  show udiff M.q M'.q k 0 = _
  simp only [Udat]
  rw [eq_div_iff (mul_ne_zero h0 h0'), ← h]
  ring

/-- `φ₊(x) = e^{ik(1-T₁)} ψ(τ(x)) / w(x)` -/
lemma jost_eq_psi (M : Med) (k x : ℝ) :
    jost M.q k x = cexp (I * k * (1 - M.T1)) * M.psi k (M.tau x) / (M.w x : ℂ) := by
  rw [← M.Psi_eq_psi_tau, Med.Psi]
  have hw : (M.w x : ℂ) ≠ 0 := by exact_mod_cast (M.w_pos x).ne'
  have hc : cexp (I * k * (1 - M.T1)) * cexp (-(I * k * (1 - M.T1))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [eq_div_iff hw]
  linear_combination (-(M.w x : ℂ) * jost M.q k x) * hc

end PaperVerify.IM2

#print axioms PaperVerify.IM2.mfun_sub_one_le
#print axioms PaperVerify.IM2.Fdat_sub_eq_Udat
