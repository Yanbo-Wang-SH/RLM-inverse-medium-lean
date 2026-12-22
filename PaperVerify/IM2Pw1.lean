import PaperVerify.RLMRemMain

/-! # prop:pw, part 1 — the bound `|u'| ≤ C ‖h‖_{C²}`

`u = p̃ - p`, `P = p̃ + p`, `χ₁ = (h/P)'` (`dHP`).  For `|k| ≥ 1`:
* `|P''| ≤ C` (lem:H): `p'' = ik(q' - 2pp') = -2ik((p-ν)p' + ν(p'-ν'))`, with lem:H (i), (ii);
* one more integration by parts (`h(1) = h'(1) = 0`):
  `u'(x) = χ₁(x) + P(x) ∫_x^1 (χ₁/P)' Φ(x,t) dt`, hence `|u'| ≤ C ‖h‖_{C²}`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- `p'` and `p''` -/
noncomputable def dimp (N : Med) (k x : ℝ) : ℂ := I * k * (1 + N.q x) - I * k * imp N.q k x ^ 2
noncomputable def d2imp (N : Med) (k x : ℝ) : ℂ :=
  I * k * (N.q1 x) - 2 * (I * k) * imp N.q k x * dimp N k x

lemma hasDerivAt_dimp (N : Med) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (dimp N k) (d2imp N k x) x := by
  have hi := hasDerivAt_imp N.hμ0 N.hd N.hc1 N.h0 N.hμ hk x
  have hq : HasDerivAt (fun x => (1:ℂ) + (N.q x : ℂ)) (N.q1 x : ℂ) x :=
    (N.hd x).ofReal_comp.const_add 1
  have h := (hq.const_mul (I * (k:ℂ))).sub ((hi.mul hi).const_mul (I * (k:ℂ)))
  have e : dimp N k = fun y => I * k * (1 + (N.q y : ℂ)) - I * k * (imp N.q k y * imp N.q k y) := by
    funext y; simp only [dimp]; ring
  rw [e]
  exact h.congr_deriv (by simp only [d2imp, dimp]; ring)

lemma continuous_dimp (N : Med) {k : ℝ} (hk : k ≠ 0) : Continuous (dimp N k) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_dimp N hk x).continuousAt

lemma continuous_d2imp (N : Med) {k : ℝ} (hk : k ≠ 0) : Continuous (d2imp N k) := by
  have h1 : Continuous fun x => I * (k:ℂ) * (N.q1 x : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp N.hc1)
  have h2 : Continuous fun x => 2 * (I * (k:ℂ)) * imp N.q k x * dimp N k x :=
    (continuous_const.mul (continuous_imp N.hμ0 N.hd N.hc1 N.h0 N.hμ hk)).mul (continuous_dimp N hk)
  exact h1.sub h2

/-- **lem:H** for the second derivative: `|p''| ≤ C` for `|k| ≥ 1` -/
lemma d2imp_le {N : Med} {μ Q : ℝ} (hZ : N.InZ μ Q) {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖d2imp N k x‖ ≤ 2 * (Med.Hbar μ Q * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) +
      Med.Nbar Q * Med.H1bar μ Q) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := by linarith
  have h1 : ‖imp N.q k x - nu N.q x‖ ≤ Med.Hbar μ Q / |k| := N.imp_sub_nu_le hZ hk0 hx
  have h2 : ‖dimp N k x - nu' N.q N.q1 x‖ ≤ Med.H1bar μ Q / |k| := N.imp_deriv_sub_le hZ hk0 hx
  have h3 : ‖dimp N k x‖ ≤ Q / (2 * Real.sqrt μ) + Med.H1bar μ Q := imp_deriv_le hZ hk hx
  have hν := hZ.nu_le x
  have hn := N.nu_pos x
  have hH := Hbar_nonneg hZ
  have hH1 := H1bar_nonneg hZ
  have hq1 : (N.q1 x : ℂ) = 2 * (nu N.q x : ℂ) * (nu' N.q N.q1 x : ℂ) := by
    have : N.q1 x = 2 * nu N.q x * nu' N.q N.q1 x := by unfold nu'; field_simp
    exact_mod_cast this
  have e : d2imp N k x = -(2 * (I * (k:ℂ))) * ((imp N.q k x - nu N.q x) * dimp N k x +
      (nu N.q x : ℂ) * (dimp N k x - nu' N.q N.q1 x)) := by
    simp only [d2imp]; rw [hq1]; ring
  have hn2 : ‖-(2 * (I * (k:ℂ)))‖ = 2 * |k| := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; simp
  have hA : ‖(imp N.q k x - nu N.q x) * dimp N k x‖ ≤
      Med.Hbar μ Q / |k| * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) := by
    rw [norm_mul]
    exact mul_le_mul h1 h3 (norm_nonneg _) (div_nonneg hH hkp.le)
  have hB : ‖(nu N.q x : ℂ) * (dimp N k x - nu' N.q N.q1 x)‖ ≤
      Med.Nbar Q * (Med.H1bar μ Q / |k|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    exact mul_le_mul hν h2 (norm_nonneg _) (hn.le.trans hν)
  rw [e, norm_mul, hn2]
  calc 2 * |k| * ‖(imp N.q k x - nu N.q x) * dimp N k x +
        (nu N.q x : ℂ) * (dimp N k x - nu' N.q N.q1 x)‖
      ≤ 2 * |k| * (Med.Hbar μ Q / |k| * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) +
          Med.Nbar Q * (Med.H1bar μ Q / |k|)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) (by positivity)
    _ = _ := by field_simp

variable (M M' : Med)

/-- `P''`, `h''`, the numerator of `(h/P)'`, and `ζ = (χ₁/P)'` -/
noncomputable def PP2 (k x : ℝ) : ℂ := d2imp M k x + d2imp M' k x
noncomputable def hd2 (x : ℝ) : ℝ := M'.q2 x - M.q2 x
noncomputable def nHP (k x : ℝ) : ℂ :=
  (hd1 M M' x : ℂ) * PP M M' k x - (hd M M' x : ℂ) * PP' M M' k x
noncomputable def zeta (k x : ℝ) : ℂ :=
  ((hd2 M M' x : ℂ) * PP M M' k x - (hd M M' x : ℂ) * PP2 M M' k x) / PP M M' k x ^ 3 -
    3 * nHP M M' k x * PP' M M' k x / PP M M' k x ^ 4

lemma hasDerivAt_PP' {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (PP' M M' k) (PP2 M M' k x) x :=
  (hasDerivAt_dimp M hk x).add (hasDerivAt_dimp M' hk x)

lemma continuous_PP2 {k : ℝ} (hk : k ≠ 0) : Continuous (PP2 M M' k) :=
  (continuous_d2imp M hk).add (continuous_d2imp M' hk)

lemma hasDerivAt_dHP_div {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => dHP M M' k t / PP M M' k t) (zeta M M' k x) x := by
  have hP := hasDerivAt_PP M M' hk x
  have hP' := hasDerivAt_PP' M M' hk x
  have hh : HasDerivAt (fun t => (hd M M' t : ℂ)) (hd1 M M' x : ℂ) x :=
    (hasDerivAt_hd M M' x).ofReal_comp
  have hh1 : HasDerivAt (fun t => (hd1 M M' t : ℂ)) (hd2 M M' x : ℂ) x :=
    ((M'.hd2 x hx).sub (M.hd2 x hx)).ofReal_comp
  have hn : HasDerivAt (nHP M M' k) ((hd2 M M' x : ℂ) * PP M M' k x +
      (hd1 M M' x : ℂ) * PP' M M' k x - ((hd1 M M' x : ℂ) * PP' M M' k x +
        (hd M M' x : ℂ) * PP2 M M' k x)) x := (hh1.mul hP).sub (hh.mul hP')
  have hne := PP_ne_all (M := M) (M' := M') hk
  have hP3 : HasDerivAt (fun t => PP M M' k t ^ 3)
      (3 * PP M M' k x ^ 2 * PP' M M' k x) x := (hP.pow 3).congr_deriv (by norm_num)
  have hq := hn.div hP3 (pow_ne_zero 3 (hne x))
  have e : (fun t => dHP M M' k t / PP M M' k t) =
      fun t => nHP M M' k t / PP M M' k t ^ 3 := by
    funext t
    have := hne t
    simp only [dHP, nHP]; field_simp
  rw [e]
  refine hq.congr_deriv ?_
  have := hne x
  simp only [zeta, nHP]
  field_simp
  ring

lemma continuousOn_zeta {k : ℝ} (hk : k ≠ 0) : ContinuousOn (zeta M M' k) (Icc 0 1) := by
  have hne := PP_ne_all (M := M) (M' := M') hk
  have hP := continuous_PP M M' hk
  have hP' := continuous_PP' M M' hk
  have hP2 := continuous_PP2 M M' hk
  have c0 : Continuous fun s => (hd M M' s : ℂ) := Complex.continuous_ofReal.comp (continuous_hd M M')
  have c1 : Continuous fun s => (hd1 M M' s : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_hd1 M M')
  have c2 : ContinuousOn (fun s => (hd2 M M' s : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (M'.hc2.sub M.hc2)
  have cn : Continuous (nHP M M' k) := (c1.mul hP).sub (c0.mul hP')
  exact (((c2.mul hP.continuousOn).sub (c0.mul hP2).continuousOn).div (hP.pow 3).continuousOn
    fun s _ => pow_ne_zero 3 (hne s)).sub
    (((continuous_const.mul cn).mul hP').continuousOn.div (hP.pow 4).continuousOn
      fun s _ => pow_ne_zero 4 (hne s))

section

variable {M M'} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

/-- the second integration by parts -/
lemma ibp2 {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h1 : hd1 M M' 1 = 0) :
    -(I * k) * ∫ s in x..1, dHP M M' k s * jj M M' k s =
      dHP M M' k x / PP M M' k x * jj M M' k x + ∫ s in x..1, zeta M M' k s * jj M M' k s := by
  have hne := PP_ne_all (M := M) (M' := M') hk
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have cd := continuousOn_dHP hZ hZ' hk
  have cP := continuous_PP M M' hk
  have cj := continuous_jj M M' k
  have cz := continuousOn_zeta M M' hk
  have cF : ContinuousOn (fun t => dHP M M' k t / PP M M' k t * jj M M' k t) (Icc x 1) :=
    ((cd.div cP.continuousOn fun s _ => hne s).mul cj.continuousOn).mono hsub
  have hder : ∀ t ∈ Ioo x 1, HasDerivAt (fun t => dHP M M' k t / PP M M' k t * jj M M' k t)
      (zeta M M' k t * jj M M' k t + I * k * (dHP M M' k t * jj M M' k t)) t := by
    intro t ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
    have := (hasDerivAt_dHP_div M M' hk ht').mul (hasDerivAt_jj M M' hk t)
    refine this.congr_deriv ?_
    have hP := hne t
    field_simp
  have i1 : IntervalIntegrable (fun t => zeta M M' k t * jj M M' k t) volume x 1 :=
    ((cz.mul cj.continuousOn).mono hsub).intervalIntegrable_of_Icc hx.2
  have i2 : IntervalIntegrable (fun t => I * k * (dHP M M' k t * jj M M' k t)) volume x 1 :=
    ((continuousOn_const.mul (cd.mul cj.continuousOn)).mono hsub).intervalIntegrable_of_Icc hx.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 cF hder (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at hftc
  have hd1' : dHP M M' k 1 = 0 := by simp [dHP, h1, hd_one]
  have hftc' : (∫ t in x..1, zeta M M' k t * jj M M' k t) +
      I * k * ∫ t in x..1, dHP M M' k t * jj M M' k t =
      dHP M M' k 1 / PP M M' k 1 * jj M M' k 1 - dHP M M' k x / PP M M' k x * jj M M' k x := hftc
  rw [hd1', zero_div, zero_mul, zero_sub] at hftc'
  linear_combination -hftc'

/-- `u' = χ₁ + P ∫ (χ₁/P)' Φ` -/
lemma du_eq {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h1 : hd1 M M' 1 = 0) :
    I * k * (hd M M' x : ℂ) - I * k * (udiff M.q M'.q k x + 2 * imp M.q k x) * udiff M.q M'.q k x =
      dHP M M' k x + PP M M' k x *
        ((∫ s in x..1, zeta M M' k s * jj M M' k s) / jj M M' k x) := by
  have hP := PP_ne_all (M := M) (M' := M') hk x
  have hj := jj_ne (M := M) (M' := M') hk x
  have hPu : udiff M.q M'.q k x + 2 * imp M.q k x = PP M M' k x := by
    simp only [PP, udiff]; ring
  have hu := u_decomp_phys hZ hZ' hk hx
  have hib := ibp2 hZ hZ' hk hx h1
  rw [hPu, hu, uw]
  have e1 : I * k * (hd M M' x : ℂ) - I * k * PP M M' k x * ((hd M M' x : ℂ) / PP M M' k x +
      (∫ s in x..1, dHP M M' k s * jj M M' k s) / jj M M' k x) =
      (-(I * k) * ∫ s in x..1, dHP M M' k s * jj M M' k s) * (PP M M' k x / jj M M' k x) := by
    field_simp
    ring
  rw [e1, hib]
  field_simp

/-- constants -/
noncomputable def Czt (μ Q : ℝ) : ℝ :=
  ((2 * Med.Nbar Q + 2 * Med.Hbar μ Q) + 4 * (Med.Hbar μ Q * (Q / (2 * Real.sqrt μ) +
      Med.H1bar μ Q) + Med.Nbar Q * Med.H1bar μ Q)) / alP μ Q ^ 3 +
    3 * ((2 * Med.Nbar Q + 2 * Med.Hbar μ Q) + (Q / Real.sqrt μ + 2 * Med.H1bar μ Q)) *
      (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) / alP μ Q ^ 4

lemma zeta_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {S : ℝ}
    (hS : |hd M M' x| ≤ S ∧ |hd1 M M' x| ≤ S ∧ |hd2 M M' x| ≤ S) :
    ‖zeta M M' k x‖ ≤ Czt μ Q * S := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hα := alP_pos hZ hZ'
  have hPge : alP μ Q ≤ ‖PP M M' k x‖ := PP_norm_ge hZ hZ' hk0 hx
  have hPle := PP_norm_le hZ hZ' hk hx
  have hP1 := PP'_norm_le hZ hZ' hk hx
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS.1
  have hP2 : ‖PP2 M M' k x‖ ≤ 4 * (Med.Hbar μ Q * (Q / (2 * Real.sqrt μ) + Med.H1bar μ Q) +
      Med.Nbar Q * Med.H1bar μ Q) := by
    have a := d2imp_le hZ hk hx
    have b := d2imp_le hZ' hk hx
    calc ‖PP2 M M' k x‖ ≤ ‖d2imp M k x‖ + ‖d2imp M' k x‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hPb0 : 0 ≤ 2 * Med.Nbar Q + 2 * Med.Hbar μ Q := (norm_nonneg _).trans hPle
  have hP1b0 : 0 ≤ Q / Real.sqrt μ + 2 * Med.H1bar μ Q := (norm_nonneg _).trans hP1
  have hP2b0 := (norm_nonneg _).trans hP2
  have t1 : ‖(hd2 M M' x : ℂ) * PP M M' k x - (hd M M' x : ℂ) * PP2 M M' k x‖ ≤
      S * (2 * Med.Nbar Q + 2 * Med.Hbar μ Q) + S * (4 * (Med.Hbar μ Q * (Q / (2 * Real.sqrt μ) +
        Med.H1bar μ Q) + Med.Nbar Q * Med.H1bar μ Q)) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hS.2.2 hPle (norm_nonneg _) hS0
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hS.1 hP2 (norm_nonneg _) hS0
  have t2 : ‖nHP M M' k x‖ ≤ S * (2 * Med.Nbar Q + 2 * Med.Hbar μ Q) +
      S * (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hS.2.1 hPle (norm_nonneg _) hS0
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hS.1 hP1 (norm_nonneg _) hS0
  have t3 : ‖3 * nHP M M' k x * PP' M M' k x‖ ≤ 3 * (S * (2 * Med.Nbar Q + 2 * Med.Hbar μ Q) +
      S * (Q / Real.sqrt μ + 2 * Med.H1bar μ Q)) * (Q / Real.sqrt μ + 2 * Med.H1bar μ Q) := by
    rw [norm_mul, norm_mul]
    have h3 : ‖(3:ℂ)‖ = 3 := by simp
    rw [h3]
    exact mul_le_mul (mul_le_mul_of_nonneg_left t2 (by norm_num)) hP1 (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans t2))
  have a3 : alP μ Q ^ 3 ≤ ‖PP M M' k x‖ ^ 3 := pow_le_pow_left₀ hα.le hPge 3
  have a4 : alP μ Q ^ 4 ≤ ‖PP M M' k x‖ ^ 4 := pow_le_pow_left₀ hα.le hPge 4
  unfold zeta
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, norm_pow]
  have u1 := div_le_div₀ ((norm_nonneg _).trans t1) t1 (pow_pos hα 3) a3
  have u2 := div_le_div₀ ((norm_nonneg _).trans t3) t3 (pow_pos hα 4) a4
  refine (add_le_add u1 u2).trans (le_of_eq ?_)
  unfold Czt
  ring

/-- the constant in `|u'| ≤ C ‖h‖_{C²}` -/
noncomputable def CdU (μ Q : ℝ) : ℝ :=
  2 * CdHP μ Q + (2 * Med.Nbar Q + 2 * Med.Hbar μ Q) *
    (Czt μ Q * (Med.Ebar μ Q / μ) * Med.Ebar μ Q)

/-- **`|u'| ≤ C ‖h‖_{C²}`** for `|k| ≥ 1` -/
theorem du_norm_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h1 : hd1 M M' 1 = 0)
    {S : ℝ} (hS : ∀ t ∈ Icc (0:ℝ) 1, |hd M M' t| ≤ S ∧ |hd1 M M' t| ≤ S ∧ |hd2 M M' t| ≤ S) :
    ‖I * k * (hd M M' x : ℂ) - I * k * (udiff M.q M'.q k x + 2 * imp M.q k x) *
      udiff M.q M'.q k x‖ ≤ CdU μ Q * S := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hμ := hZ.hμ
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x hx).1
  have hα := alP_pos hZ hZ'
  have hPle := PP_norm_le hZ hZ' hk hx
  have hPb0 : 0 ≤ 2 * Med.Nbar Q + 2 * Med.Hbar μ Q := (norm_nonneg _).trans hPle
  have hC0 : 0 ≤ CdHP μ Q := by
    have := H1bar_nonneg hZ; have := hZ.hQ
    unfold CdHP; positivity
  have hCz0 : 0 ≤ Czt μ Q * S := (norm_nonneg _).trans (zeta_le hZ hZ' hk hx (hS x hx))
  rw [du_eq hZ hZ' hk0 hx h1]
  have hd : ‖dHP M M' k x‖ ≤ 2 * CdHP μ Q * S := by
    refine (dHP_norm_le hZ hZ' hk hx).trans ?_
    have := (hS x hx).1; have := (hS x hx).2.1
    nlinarith
  have hint : ‖∫ s in x..1, zeta M M' k s * jj M M' k s‖ ≤ Czt μ Q * S * (Med.Ebar μ Q / μ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Czt μ Q * S * (Med.Ebar μ Q / μ)) (a := x) (b := 1)
      (f := fun s => zeta M M' k s * jj M M' k s) (fun s hs => by
        rw [uIoc_of_le hx.2] at hs
        have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hs.1.le, hs.2⟩
        rw [norm_mul]
        exact mul_le_mul (zeta_le hZ hZ' hk hs' (hS s hs')) (jj_norm_le hZ hZ' hk0 hs')
          (norm_nonneg _) hCz0)
    refine h.trans ?_
    have h01 : |1 - x| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
    have : 0 ≤ Czt μ Q * S * (Med.Ebar μ Q / μ) := mul_nonneg hCz0 (by positivity)
    nlinarith
  have hj := jj_norm_ge hZ hZ' hk0 hx
  have hjp : 0 < ‖jj M M' k x‖ := lt_of_lt_of_le (by positivity) hj
  have hq : ‖(∫ s in x..1, zeta M M' k s * jj M M' k s) / jj M M' k x‖ ≤
      Czt μ Q * S * (Med.Ebar μ Q / μ) * Med.Ebar μ Q := by
    rw [norm_div, div_le_iff₀ hjp]
    have h0 : 0 ≤ Czt μ Q * S * (Med.Ebar μ Q / μ) * Med.Ebar μ Q :=
      mul_nonneg (mul_nonneg hCz0 (by positivity)) hE.le
    calc _ ≤ Czt μ Q * S * (Med.Ebar μ Q / μ) := hint
      _ = Czt μ Q * S * (Med.Ebar μ Q / μ) * Med.Ebar μ Q * (1 / Med.Ebar μ Q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hj h0
  calc ‖dHP M M' k x + PP M M' k x *
        ((∫ s in x..1, zeta M M' k s * jj M M' k s) / jj M M' k x)‖
      ≤ ‖dHP M M' k x‖ + ‖PP M M' k x‖ *
          ‖(∫ s in x..1, zeta M M' k s * jj M M' k s) / jj M M' k x‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 2 * CdHP μ Q * S + (2 * Med.Nbar Q + 2 * Med.Hbar μ Q) *
          (Czt μ Q * S * (Med.Ebar μ Q / μ) * Med.Ebar μ Q) :=
        add_le_add hd (mul_le_mul hPle hq (norm_nonneg _) hPb0)
    _ = _ := by unfold CdU; ring

end

end PaperVerify.IM2

#print axioms PaperVerify.IM2.du_norm_le
