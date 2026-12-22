import PaperVerify.IM2TwoMed
import PaperVerify.IM2SharpCore

/-! # thm:global / thm:sharp — two media in the mean travel-time variable

For two media `M`, `M'` and a common `T ≥ T₁, T̃₁`: `ta = τ∘X̄`, `tb = τ̃∘X̄` (`X̄` the inverse of
the mean travel time), the product `psi2 = ψ(ta) ψ̃(tb)` with its triangular kernel `Ltw`
(thm:global, Step 1), and `gtw h = (h/(w w̃ ρ))∘X̄`, for which
`∫₀^S gtw·psi2 = ψ(0) ψ̃(0) Udat/(-ik)`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.TransOp (mt)

variable (M M' : Med)

/-- `τ(X̄ s)` and `τ̃(X̄ s)` -/
noncomputable def ta (s : ℝ) : ℝ := M.tau ((meanClock M M').X s)
noncomputable def tb (s : ℝ) : ℝ := M'.tau ((meanClock M M').X s)

lemma ta_add_tb (s : ℝ) : (ta M M' s + tb M M' s) / 2 = s := by
  rw [ta, tb, ← meanClock_r, Clock.r_X]

lemma ta_continuous : Continuous (ta M M') := M.tau_continuous.comp (meanClock M M').X_continuous
lemma tb_continuous : Continuous (tb M M') := M'.tau_continuous.comp (meanClock M M').X_continuous

lemma ta_mem {s : ℝ} (hs : s ∈ Icc 0 (meanClock M M').S) : ta M M' s ∈ Icc 0 M.T1 :=
  M.tau_mem_Icc ((meanClock M M').X_mem_Icc hs)
lemma tb_mem {s : ℝ} (hs : s ∈ Icc 0 (meanClock M M').S) : tb M M' s ∈ Icc 0 M'.T1 :=
  M'.tau_mem_Icc ((meanClock M M').X_mem_Icc hs)

lemma ta_r (x : ℝ) : ta M M' ((meanClock M M').r x) = M.tau x := by rw [ta, Clock.X_r]
lemma tb_r (x : ℝ) : tb M M' ((meanClock M M').r x) = M'.tau x := by rw [tb, Clock.X_r]

lemma meanS : (meanClock M M').S = (M.T1 + M'.T1) / 2 := meanClock_r M M' 1

lemma meanS_le {T : ℝ} (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) : (meanClock M M').S ≤ T := by
  rw [meanS]; linarith

/-- the product `ψ(τ) ψ̃(τ̃)` as a function of the mean travel time (extended by `e^{2iks}`) -/
noncomputable def psi2 (T k s : ℝ) : ℂ :=
  cexp (2 * I * k * s) + (Ioc 0 (meanClock M M').S).indicator (fun s =>
    (cexp (I * k * ta M M' s) * mt M.Vg T k (ta M M' s)) *
      (cexp (I * k * tb M M' s) * mt M'.Vg T k (tb M M' s)) - cexp (2 * I * k * s)) s

/-- the kernel `L₂` as a function of the mean travel time (extended by `0`) -/
noncomputable def Ltw (T s θ : ℝ) : ℝ :=
  (Ioc 0 (meanClock M M').S).indicator
    (fun s => Lprod M.Vg M'.Vg T (ta M M' s) (tb M M' s) θ) s

lemma psi2_of_mem {T k s : ℝ} (h : s ∈ Ioc 0 (meanClock M M').S) :
    psi2 M M' T k s = (cexp (I * k * ta M M' s) * mt M.Vg T k (ta M M' s)) *
      (cexp (I * k * tb M M' s) * mt M'.Vg T k (tb M M' s)) := by
  rw [psi2, indicator_of_mem h]; ring

lemma psi2_of_not_mem {T k s : ℝ} (h : s ∉ Ioc 0 (meanClock M M').S) :
    psi2 M M' T k s = cexp (2 * I * k * s) := by
  rw [psi2, indicator_of_notMem h, add_zero]

lemma Ltw_of_mem {T s θ : ℝ} (h : s ∈ Ioc 0 (meanClock M M').S) :
    Ltw M M' T s θ = Lprod M.Vg M'.Vg T (ta M M' s) (tb M M' s) θ := by
  rw [Ltw, indicator_of_mem h]

lemma Ltw_of_not_mem {T s θ : ℝ} (h : s ∉ Ioc 0 (meanClock M M').S) :
    Ltw M M' T s θ = 0 := by
  rw [Ltw, indicator_of_notMem h]

/-- **thm:global, Step 1**: the triangular representation of `ψ ψ̃`. -/
lemma psi2_rep {A T : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t, |M.Vg t| ≤ A) (hA' : ∀ t, |M'.Vg t| ≤ A)
    (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) (k s : ℝ) :
    psi2 M M' T k s = cexp (2 * I * k * s) +
      ∫ θ in Ioc s (2 * T), (Ltw M M' T s θ : ℂ) * cexp (2 * I * k * θ) := by
  by_cases h : s ∈ Ioc 0 (meanClock M M').S
  · have ha := ta_mem M M' ⟨h.1.le, h.2⟩
    have hb := tb_mem M M' ⟨h.1.le, h.2⟩
    have hL : ∀ θ, Ltw M M' T s θ = Lprod M.Vg M'.Vg T (ta M M' s) (tb M M' s) θ :=
      fun θ => Ltw_of_mem M M' h
    simp only [hL]
    rw [psi2_of_mem M M' h, cor_prod hA0 M.Vg_measurable hA M'.Vg_measurable hA' k ha.1
      (ha.2.trans hT) hb.1 (hb.2.trans hT'), ta_add_tb]
  · have hL : ∀ θ, Ltw M M' T s θ = 0 := fun θ => Ltw_of_not_mem M M' h
    have hz : ∫ θ in Ioc s (2 * T), (Ltw M M' T s θ : ℂ) * cexp (2 * I * k * θ) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun θ => ?_)
      show (Ltw M M' T s θ : ℂ) * cexp (2 * I * k * θ) = 0
      rw [hL θ, Complex.ofReal_zero, zero_mul]
    rw [hz, add_zero, psi2_of_not_mem M M' h]

lemma abs_Ltw_le {A T : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t, |M.Vg t| ≤ A) (hA' : ∀ t, |M'.Vg t| ≤ A)
    (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) (s θ : ℝ) :
    |Ltw M M' T s θ| ≤ 4 * (A * T * Real.exp (A * T ^ 2) / 2) +
      4 * T * (A * T * Real.exp (A * T ^ 2) / 2) ^ 2 := by
  have hT0 : 0 ≤ T := M.T1_pos.le.trans hT
  by_cases h : s ∈ Ioc 0 (meanClock M M').S
  · have ha := ta_mem M M' ⟨h.1.le, h.2⟩
    have hb := tb_mem M M' ⟨h.1.le, h.2⟩
    rw [Ltw_of_mem M M' h]
    exact abs_Lprod_le hA0 M.Vg_measurable hA M'.Vg_measurable hA' ha.1 (ha.2.trans hT) hb.1
      (hb.2.trans hT') θ
  · rw [Ltw_of_not_mem M M' h, abs_zero]
    positivity

lemma measurable_LprodComp {A T : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t, |M.Vg t| ≤ A)
    (hA' : ∀ t, |M'.Vg t| ≤ A) :
    Measurable fun p : ℝ × ℝ => Lprod M.Vg M'.Vg T (ta M M' p.1) (tb M M' p.1) p.2 :=
  measurable_Lprod_comp hA0 M.Vg_measurable hA M'.Vg_measurable hA'
    (ta_continuous M M').measurable (tb_continuous M M').measurable

lemma Ltw_eq_indicator (T : ℝ) (p : ℝ × ℝ) :
    Ltw M M' T p.1 p.2 = {p : ℝ × ℝ | p.1 ∈ Ioc 0 (meanClock M M').S}.indicator
      (fun p : ℝ × ℝ => Lprod M.Vg M'.Vg T (ta M M' p.1) (tb M M' p.1) p.2) p := by
  by_cases h : p.1 ∈ Ioc 0 (meanClock M M').S
  · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ∈ Ioc 0 (meanClock M M').S} from h)]
    exact Ltw_of_mem M M' h
  · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ∈ Ioc 0 (meanClock M M').S} from h)]
    exact Ltw_of_not_mem M M' h

lemma measurable_Ltw {A T : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t, |M.Vg t| ≤ A)
    (hA' : ∀ t, |M'.Vg t| ≤ A) : Measurable fun p : ℝ × ℝ => Ltw M M' T p.1 p.2 := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc 0 (meanClock M M').S} :=
    measurable_fst measurableSet_Ioc
  have hI := (measurable_LprodComp M M' (T := T) hA0 hA hA').indicator hS
  have e : (fun p : ℝ × ℝ => Ltw M M' T p.1 p.2) =
      {p : ℝ × ℝ | p.1 ∈ Ioc 0 (meanClock M M').S}.indicator
        (fun p : ℝ × ℝ => Lprod M.Vg M'.Vg T (ta M M' p.1) (tb M M' p.1) p.2) :=
    funext (Ltw_eq_indicator M M' T)
  rw [e]; exact hI

/-- for `k ≠ 0`, `psi2` is the product of the two Liouville-transformed Jost solutions -/
lemma psi2_eq {T : ℝ} (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) {k : ℝ} (hk : k ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc 0 (meanClock M M').S) :
    psi2 M M' T k s = M.psi k (ta M M' s) * M'.psi k (tb M M' s) := by
  have ha := ta_mem M M' ⟨hs.1.le, hs.2⟩
  have hb := tb_mem M M' ⟨hs.1.le, hs.2⟩
  rw [psi2_of_mem M M' hs, M.psi_eq_e_mfun, M'.psi_eq_e_mfun, M.mfun_eq_mt_of_le hT hk ha,
    M'.mfun_eq_mt_of_le hT' hk hb]

/-! ### the function `g` -/

/-- `D = w w̃ ρ` and its derivative -/
noncomputable def Dx (x : ℝ) : ℝ := M.w x * M'.w x * (meanClock M M').ρ x
noncomputable def Dx1 (x : ℝ) : ℝ :=
  M.q1 x / (4 * M.w x ^ 3) * M'.w x * (meanClock M M').ρ x +
    M.w x * (M'.q1 x / (4 * M'.w x ^ 3)) * (meanClock M M').ρ x +
    M.w x * M'.w x * ((nu' M.q M.q1 x + nu' M'.q M'.q1 x) / 2)

lemma Dx_pos (x : ℝ) : 0 < Dx M M' x :=
  mul_pos (mul_pos (M.w_pos x) (M'.w_pos x)) ((meanClock M M').hpos x)

lemma hasDerivAt_ρ (x : ℝ) : HasDerivAt (meanClock M M').ρ
    ((nu' M.q M.q1 x + nu' M'.q M'.q1 x) / 2) x :=
  ((hasDerivAt_nu M.hμ0 M.hd M.hc1 M.h0 M.hμ x).add
    (hasDerivAt_nu M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ x)).div_const 2

lemma hasDerivAt_Dx (x : ℝ) : HasDerivAt (Dx M M') (Dx1 M M' x) x :=
  (((M.hasDerivAt_w x).mul (M'.hasDerivAt_w x)).mul (hasDerivAt_ρ M M' x)).congr_deriv
    (by simp only [Dx1, Pi.mul_apply]; ring)

lemma w_continuous (N : Med) : Continuous N.w :=
  continuous_iff_continuousAt.2 fun x => (N.hasDerivAt_w x).continuousAt

lemma Dx_continuous : Continuous (Dx M M') :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Dx M M' x).continuousAt

lemma Dx1_continuous : Continuous (Dx1 M M') := by
  have hw := w_continuous M
  have hw' := w_continuous M'
  have hρ := (meanClock M M').hc
  have h1 : Continuous fun x => M.q1 x / (4 * M.w x ^ 3) :=
    M.hc1.div (continuous_const.mul (hw.pow 3)) fun x => by have := M.w_pos x; positivity
  have h1' : Continuous fun x => M'.q1 x / (4 * M'.w x ^ 3) :=
    M'.hc1.div (continuous_const.mul (hw'.pow 3)) fun x => by have := M'.w_pos x; positivity
  have h2 : Continuous fun x => (nu' M.q M.q1 x + nu' M'.q M'.q1 x) / 2 :=
    ((continuous_nu' M.hμ0 M.hd M.hc1 M.h0 M.hμ).add
      (continuous_nu' M'.hμ0 M'.hd M'.hc1 M'.h0 M'.hμ)).div_const 2
  exact (((h1.mul hw').mul hρ).add ((hw.mul h1').mul hρ)).add ((hw.mul hw').mul h2)

/-- `J = 1/(w w̃ ρ)` and its derivative -/
noncomputable def Jx (x : ℝ) : ℝ := (Dx M M' x)⁻¹
noncomputable def Jx1 (x : ℝ) : ℝ := -Dx1 M M' x / Dx M M' x ^ 2

lemma hasDerivAt_Jx (x : ℝ) : HasDerivAt (Jx M M') (Jx1 M M' x) x :=
  (hasDerivAt_Dx M M' x).inv (Dx_pos M M' x).ne'

lemma Jx_continuous : Continuous (Jx M M') :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Jx M M' x).continuousAt

lemma Jx1_continuous : Continuous (Jx1 M M') :=
  (Dx1_continuous M M').neg.div ((Dx_continuous M M').pow 2) fun x =>
    pow_ne_zero 2 (Dx_pos M M' x).ne'

/-- `g = (h J)∘X̄` and its derivative `g₁ = ((h₁ J + h J₁)/ρ)∘X̄` -/
noncomputable def gtw (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  h ((meanClock M M').X s) * Jx M M' ((meanClock M M').X s)
noncomputable def gtw1 (h h1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  (h1 ((meanClock M M').X s) * Jx M M' ((meanClock M M').X s) +
    h ((meanClock M M').X s) * Jx1 M M' ((meanClock M M').X s)) *
    ((meanClock M M').ρ ((meanClock M M').X s))⁻¹

lemma gtw_continuous {h : ℝ → ℝ} (hh : Continuous h) : Continuous (gtw M M' h) :=
  (hh.comp (meanClock M M').X_continuous).mul
    ((Jx_continuous M M').comp (meanClock M M').X_continuous)

lemma gtw_zero {h : ℝ → ℝ} (hh0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → h t = 0) {s : ℝ}
    (hs : s ∉ Ioo 0 (meanClock M M').S) : gtw M M' h s = 0 := by
  simp [gtw, hh0 _ ((meanClock M M').X_not_mem_Ioo hs)]

lemma gtw_r (h : ℝ → ℝ) (x : ℝ) : gtw M M' h ((meanClock M M').r x) = h x * Jx M M' x := by
  simp [gtw, Clock.X_r]

lemma hasDerivAt_gtw {h h1 : ℝ → ℝ} (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h (h1 x) x) {s : ℝ}
    (hs : s ∈ Ioo 0 (meanClock M M').S) : HasDerivAt (gtw M M' h) (gtw1 M M' h h1 s) s := by
  have hx := (meanClock M M').X_mem_Ioo hs
  have h1' := ((hd _ hx).mul (hasDerivAt_Jx M M' _)).comp s ((meanClock M M').hasDerivAt_X s)
  exact h1'

lemma gtw1_continuousOn {h h1 : ℝ → ℝ} (hh : Continuous h) (hh1 : ContinuousOn h1 (Icc 0 1)) :
    ContinuousOn (gtw1 M M' h h1) (Icc 0 (meanClock M M').S) := by
  have hX := (meanClock M M').X_continuous
  have hm : MapsTo (meanClock M M').X (Icc 0 (meanClock M M').S) (Icc 0 1) :=
    fun s hs => (meanClock M M').X_mem_Icc hs
  have c1 : ContinuousOn (fun s => h1 ((meanClock M M').X s)) (Icc 0 (meanClock M M').S) :=
    hh1.comp hX.continuousOn hm
  have c2 : Continuous fun s => Jx M M' ((meanClock M M').X s) := (Jx_continuous M M').comp hX
  have c3 : Continuous fun s => h ((meanClock M M').X s) * Jx1 M M' ((meanClock M M').X s) :=
    (hh.comp hX).mul ((Jx1_continuous M M').comp hX)
  have c4 : Continuous fun s => ((meanClock M M').ρ ((meanClock M M').X s))⁻¹ :=
    ((meanClock M M').hc.comp hX).inv₀ fun s => ((meanClock M M').hpos _).ne'
  exact ((c1.mul c2.continuousOn).add c3.continuousOn).mul c4.continuousOn

/-- **the data in the mean travel-time variable**:
`∫₀^S g ψψ̃ = ψ(0) ψ̃(0) Udat / (-ik)` -/
theorem D_eq_Udat {T : ℝ} (hT : M.T1 ≤ T) (hT' : M'.T1 ≤ T) {h : ℝ → ℝ} (hh : Continuous h)
    {k : ℝ} (hk : k ≠ 0) :
    ∫ s in Ioc 0 (meanClock M M').S, (gtw M M' h s : ℂ) * psi2 M M' T k s =
      M.psi k 0 * M'.psi k 0 * Udat M.q M'.q h k / (-(I * k)) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hS := (meanClock M M').S_pos
  have hGc : Continuous fun s => (gtw M M' h s : ℂ) *
      (M.psi k (ta M M' s) * M'.psi k (tb M M' s)) :=
    (Complex.continuous_ofReal.comp (gtw_continuous M M' hh)).mul
      (((M.continuous_psi k).comp (ta_continuous M M')).mul
        ((M'.continuous_psi k).comp (tb_continuous M M')))
  have e1 : ∫ s in Ioc 0 (meanClock M M').S, (gtw M M' h s : ℂ) * psi2 M M' T k s =
      ∫ s in (0:ℝ)..(meanClock M M').S, (gtw M M' h s : ℂ) *
        (M.psi k (ta M M' s) * M'.psi k (tb M M' s)) := by
    rw [intervalIntegral.integral_of_le hS.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      simp only [psi2_eq M M' hT hT' hk hs]
  rw [e1, ← (meanClock M M').integral_r hGc]
  set c : ℂ := cexp (I * k * (1 - M.T1)) with hc
  set c' : ℂ := cexp (I * k * (1 - M'.T1)) with hc'
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hc0' : c' ≠ 0 := Complex.exp_ne_zero _
  have hp0 := M.psi0_ne hk
  have hp0' := M'.psi0_ne hk
  have e2 : ∫ x in (0:ℝ)..1, (gtw M M' h ((meanClock M M').r x) : ℂ) *
      (M.psi k (ta M M' ((meanClock M M').r x)) * M'.psi k (tb M M' ((meanClock M M').r x))) *
      ((meanClock M M').ρ x : ℂ) =
      (c * c')⁻¹ * ∫ t in (0:ℝ)..1, (h t : ℂ) * (jost M.q k t * jost M'.q k t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hw : (M.w x : ℂ) ≠ 0 := by exact_mod_cast (M.w_pos x).ne'
    have hw' : (M'.w x : ℂ) ≠ 0 := by exact_mod_cast (M'.w_pos x).ne'
    have hρ : ((meanClock M M').ρ x : ℂ) ≠ 0 := by exact_mod_cast ((meanClock M M').hpos x).ne'
    simp only [gtw_r, ta_r, tb_r, jost_eq_psi, Jx, Dx]
    rw [← hc, ← hc']
    push_cast
    field_simp
  have j0 : jost M.q k 0 = c * M.psi k 0 := by
    rw [jost_eq_psi, M.tau_zero, M.w_zero]; simp [hc]
  have j0' : jost M'.q k 0 = c' * M'.psi k 0 := by
    rw [jost_eq_psi, M'.tau_zero, M'.w_zero]; simp [hc']
  rw [e2, Udat, j0, j0']
  field_simp

end PaperVerify.IM2

#print axioms PaperVerify.IM2.D_eq_Udat
