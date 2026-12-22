import PaperVerify.IM2SharpPhys2
import PaperVerify.RLMH4

/-! # thm:sharp — the estimate in the physical variable, uniformly on the class

`sharp_phys`: for media `M, M'` in the class `InZ μ Q` and `h ∈ C¹[0,1]` with `h(0) = h(1) = 0`
(continuous on `ℝ`, zero outside `(0,1)`, derivative `h₁` continuous on `[0,1]`), for `K ≥ 1`,
`‖h‖² ≤ C₁ ∫_1^K |Udat|²/k² + (C₂/K) ‖h‖² + (C₃/K²) (‖h‖² + ‖h'‖²)`,
with constants depending only on `(μ, Q)`.  This is the inequality
`‖h‖₂ ≤ C(‖D‖_{Y_K} + K^{-1/2}‖h‖₂ + K^{-1}‖h‖_{H¹})` of the proof of thm:sharp, squared;
`Udat` is `DF(q)h` (for `M' = M`) or `F(q̃) - F(q)` (for `h = q̃ - q`). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.RLM.Med (Abar Nbar Cmbar Ebar Lbar Thbar Nbar_pos)
open PaperVerify.TransOp (mt)

/-- change of variables for integrands continuous on `[0,S]` only -/
lemma Clock.integral_r_real_on (C : Clock) {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 C.S)) :
    ∫ x in (0:ℝ)..1, G (C.r x) * C.ρ x = ∫ s in (0:ℝ)..C.S, G s := by
  have himg : C.r '' uIcc 0 1 ⊆ Icc 0 C.S := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le zero_le_one] at hx
    exact C.r_mem_Icc hx
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1) (f := C.r)
    (f' := fun x => C.ρ x) (g := G) (fun x _ => C.hasDerivAt_r x) C.hc.continuousOn
    (hG.mono himg)
  rw [C.r_zero, show C.r 1 = C.S from rfl] at h
  rw [← h]; rfl

variable (M M' : Med)

lemma gtw1_r (h h1 : ℝ → ℝ) (x : ℝ) : gtw1 M M' h h1 ((meanClock M M').r x) =
    (h1 x * Jx M M' x + h x * Jx1 M M' x) * ((meanClock M M').ρ x)⁻¹ := by
  simp [gtw1, Clock.X_r]

section bounds

variable {M M'} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)
include hZ hZ'

lemma ρ_le (x : ℝ) : (meanClock M M').ρ x ≤ Nbar Q := by
  rw [meanClock_ρ]; linarith [hZ.nu_le x, hZ'.nu_le x]

lemma ρ_ge (x : ℝ) : Real.sqrt μ ≤ (meanClock M M').ρ x := by
  rw [meanClock_ρ]; linarith [hZ.nu_ge x, hZ'.nu_ge x]

lemma ww_ge (x : ℝ) : Real.sqrt μ ≤ M.w x * M'.w x := by
  have h1 := M.w_ge hZ x
  have h1' := M'.w_ge hZ' x
  calc Real.sqrt μ = Real.sqrt (Real.sqrt μ) * Real.sqrt (Real.sqrt μ) :=
        (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    _ ≤ M.w x * M'.w x := mul_le_mul h1 h1' (Real.sqrt_nonneg _) (M.w_pos x).le

lemma Dx_ge (x : ℝ) : μ ≤ Dx M M' x := by
  have h1 := ww_ge hZ hZ' x
  have h2 := ρ_ge hZ hZ' x
  calc μ = Real.sqrt μ * Real.sqrt μ := (Real.mul_self_sqrt hZ.hμ.le).symm
    _ ≤ M.w x * M'.w x * (meanClock M M').ρ x :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_pos (M.w_pos x) (M'.w_pos x)).le

lemma Jx_le (x : ℝ) : |Jx M M' x| ≤ 1 / μ := by
  have h := Dx_ge hZ hZ' x
  rw [Jx, abs_of_pos (inv_pos.2 (Dx_pos M M' x)), one_div]
  exact inv_anti₀ hZ.hμ h

omit hZ' in
lemma w_le (x : ℝ) : M.w x ≤ 1 + Nbar Q := by
  have h := hZ.nu_le x
  rw [M.nu_eq_w2] at h
  nlinarith [sq_nonneg (M.w x - 1), M.w_pos x]

/-- a bound for `|D'|` on `[0,1]` -/
noncomputable def D1bar (μ Q : ℝ) : ℝ :=
  Q / (4 * Real.sqrt (Real.sqrt μ) ^ 3) * (1 + Nbar Q) * Nbar Q +
    (1 + Nbar Q) * (Q / (4 * Real.sqrt (Real.sqrt μ) ^ 3)) * Nbar Q +
    (1 + Nbar Q) * (1 + Nbar Q) * (Q / (2 * Real.sqrt μ))

omit hZ' in
lemma w1_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |M.q1 x / (4 * M.w x ^ 3)| ≤ Q / (4 * Real.sqrt (Real.sqrt μ) ^ 3) := by
  have hm0 : 0 < Real.sqrt (Real.sqrt μ) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hZ.hμ)
  have hw := M.w_ge hZ x
  have hwp := M.w_pos x
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * M.w x ^ 3)]
  exact div_le_div₀ hZ.hQ (hZ.b1 x hx) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le hw 3) (by norm_num))

omit hZ' in
lemma nu'_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |nu' M.q M.q1 x| ≤ Q / (2 * Real.sqrt μ) := by
  have hn := M.nu_pos x
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hZ.hμ
  unfold nu'
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * nu M.q x)]
  exact div_le_div₀ hZ.hQ (hZ.b1 x hx) (by positivity)
    (mul_le_mul_of_nonneg_left (hZ.nu_ge x) (by norm_num))

lemma Dx1_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |Dx1 M M' x| ≤ D1bar μ Q := by
  have hN : 0 < Nbar Q := Nbar_pos hZ.hQ
  have a1 := w1_le hZ hx
  have a1' := w1_le hZ' hx
  have b1 := w_le hZ x
  have b1' := w_le hZ' x
  have c1 := ρ_le hZ hZ' x
  have d1 := nu'_le hZ hx
  have d1' := nu'_le hZ' hx
  have hw := M.w_pos x
  have hw' := M'.w_pos x
  have hρ := (meanClock M M').hpos x
  have e1 : |M.q1 x / (4 * M.w x ^ 3) * M'.w x * (meanClock M M').ρ x| ≤
      Q / (4 * Real.sqrt (Real.sqrt μ) ^ 3) * (1 + Nbar Q) * Nbar Q := by
    rw [abs_mul, abs_mul, abs_of_pos hw', abs_of_pos hρ]
    exact mul_le_mul (mul_le_mul a1 b1' hw'.le ((abs_nonneg _).trans a1)) c1 hρ.le
      (mul_nonneg ((abs_nonneg _).trans a1) (by linarith))
  have e2 : |M.w x * (M'.q1 x / (4 * M'.w x ^ 3)) * (meanClock M M').ρ x| ≤
      (1 + Nbar Q) * (Q / (4 * Real.sqrt (Real.sqrt μ) ^ 3)) * Nbar Q := by
    rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hρ]
    exact mul_le_mul (mul_le_mul b1 a1' (abs_nonneg _) (by linarith)) c1 hρ.le
      (mul_nonneg (by linarith) ((abs_nonneg _).trans a1'))
  have e3 : |M.w x * M'.w x * ((nu' M.q M.q1 x + nu' M'.q M'.q1 x) / 2)| ≤
      (1 + Nbar Q) * (1 + Nbar Q) * (Q / (2 * Real.sqrt μ)) := by
    rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hw']
    have hd : |(nu' M.q M.q1 x + nu' M'.q M'.q1 x) / 2| ≤ Q / (2 * Real.sqrt μ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have := abs_add_le (nu' M.q M.q1 x) (nu' M'.q M'.q1 x)
      linarith
    exact mul_le_mul (mul_le_mul b1 b1' hw'.le (by linarith)) hd (abs_nonneg _)
      (mul_nonneg (by linarith) (by linarith))
  have := abs_add_three (M.q1 x / (4 * M.w x ^ 3) * M'.w x * (meanClock M M').ρ x)
    (M.w x * (M'.q1 x / (4 * M'.w x ^ 3)) * (meanClock M M').ρ x)
    (M.w x * M'.w x * ((nu' M.q M.q1 x + nu' M'.q M'.q1 x) / 2))
  unfold Dx1 D1bar
  linarith

lemma Jx1_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |Jx1 M M' x| ≤ D1bar μ Q / μ ^ 2 := by
  have h1 := Dx1_le hZ hZ' hx
  have h2 := Dx_ge hZ hZ' x
  have hμ := hZ.hμ
  have hD := Dx_pos M M' x
  rw [Jx1, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < Dx M M' x ^ 2)]
  exact div_le_div₀ ((abs_nonneg _).trans h1) h1 (by positivity) (pow_le_pow_left₀ hμ.le h2 2)

/-- `‖h‖² ≤ N³ ‖g‖²` -/
lemma int_h_sq_le {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in (0:ℝ)..1, h x ^ 2 ≤
      Nbar Q ^ 3 * ∫ s in (0:ℝ)..(meanClock M M').S, gtw M M' h s ^ 2 := by
  have hN : 0 < Nbar Q := Nbar_pos hZ.hQ
  have e : ∫ x in (0:ℝ)..1, gtw M M' h ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x =
      ∫ s in (0:ℝ)..(meanClock M M').S, gtw M M' h s ^ 2 :=
    (meanClock M M').integral_r_real (G := fun s => gtw M M' h s ^ 2)
      ((gtw_continuous M M' hh).pow 2)
  rw [← e, ← intervalIntegral.integral_const_mul]
  have hc : Continuous fun x => Nbar Q ^ 3 *
      (gtw M M' h ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x) :=
    continuous_const.mul ((((gtw_continuous M M' hh).comp (meanClock M M').r_continuous).pow 2).mul
      (meanClock M M').hc)
  refine intervalIntegral.integral_mono_on zero_le_one ((hh.pow 2).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun x _ => ?_
  have hw := M.w_pos x
  have hw' := M'.w_pos x
  have hρ := (meanClock M M').hpos x
  have hw2 : M.w x ^ 2 ≤ Nbar Q := by rw [← M.nu_eq_w2]; exact hZ.nu_le x
  have hw2' : M'.w x ^ 2 ≤ Nbar Q := by rw [← M'.nu_eq_w2]; exact hZ'.nu_le x
  have hρN := ρ_le hZ hZ' x
  have hd : M.w x ^ 2 * M'.w x ^ 2 * (meanClock M M').ρ x ≤ Nbar Q ^ 3 := by
    calc M.w x ^ 2 * M'.w x ^ 2 * (meanClock M M').ρ x ≤ Nbar Q * Nbar Q * Nbar Q :=
          mul_le_mul (mul_le_mul hw2 hw2' (by positivity) hN.le) hρN hρ.le (by positivity)
      _ = Nbar Q ^ 3 := by ring
  have e2 : gtw M M' h ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x *
      (M.w x ^ 2 * M'.w x ^ 2 * (meanClock M M').ρ x) = h x ^ 2 := by
    rw [gtw_r, Jx, Dx]; field_simp
  calc h x ^ 2 = gtw M M' h ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x *
        (M.w x ^ 2 * M'.w x ^ 2 * (meanClock M M').ρ x) := e2.symm
    _ ≤ gtw M M' h ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x * Nbar Q ^ 3 :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- `‖g‖₁² ≤ ‖h‖²/μ` -/
lemma int_abs_g_sq_le {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in (0:ℝ)..(meanClock M M').S, |gtw M M' h s|) ^ 2 ≤
      1 / μ * ∫ x in (0:ℝ)..1, h x ^ 2 := by
  have hμ := hZ.hμ
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hS := (meanClock M M').S_pos
  have e : ∫ x in (0:ℝ)..1, |gtw M M' h ((meanClock M M').r x)| * (meanClock M M').ρ x =
      ∫ s in (0:ℝ)..(meanClock M M').S, |gtw M M' h s| :=
    (meanClock M M').integral_r_real (G := fun s => |gtw M M' h s|)
      (gtw_continuous M M' hh).abs
  have hc1 : Continuous fun x => |gtw M M' h ((meanClock M M').r x)| * (meanClock M M').ρ x :=
    (((gtw_continuous M M' hh).comp (meanClock M M').r_continuous).abs).mul (meanClock M M').hc
  have hc2 : Continuous fun x => (Real.sqrt μ)⁻¹ * |h x| := continuous_const.mul hh.abs
  have hX : 0 ≤ ∫ x in (0:ℝ)..1, h x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have h1 : ∫ s in (0:ℝ)..(meanClock M M').S, |gtw M M' h s| ≤
      (Real.sqrt μ)⁻¹ * Real.sqrt (∫ x in (0:ℝ)..1, h x ^ 2) := by
    rw [← e]
    calc ∫ x in (0:ℝ)..1, |gtw M M' h ((meanClock M M').r x)| * (meanClock M M').ρ x
        ≤ ∫ x in (0:ℝ)..1, (Real.sqrt μ)⁻¹ * |h x| := by
          refine intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable _ _)
            (hc2.intervalIntegrable _ _) fun x _ => ?_
          have hw := M.w_pos x
          have hw' := M'.w_pos x
          have hρ := (meanClock M M').hpos x
          have hww := ww_ge hZ hZ' x
          have e3 : |gtw M M' h ((meanClock M M').r x)| * (meanClock M M').ρ x =
              (M.w x * M'.w x)⁻¹ * |h x| := by
            rw [gtw_r, abs_mul, Jx, Dx, abs_of_pos (inv_pos.2 (mul_pos (mul_pos hw hw') hρ))]
            field_simp
          rw [e3]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hs hww) (abs_nonneg _)
      _ = (Real.sqrt μ)⁻¹ * ∫ x in (0:ℝ)..1, |h x| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (PaperVerify.RLM.L1_le_L2 (hh.intervalIntegrable _ _)
          ((hh.pow 2).intervalIntegrable _ _)) (inv_pos.2 hs).le
  have h0 : 0 ≤ ∫ s in (0:ℝ)..(meanClock M M').S, |gtw M M' h s| :=
    intervalIntegral.integral_nonneg hS.le fun _ _ => abs_nonneg _
  calc (∫ s in (0:ℝ)..(meanClock M M').S, |gtw M M' h s|) ^ 2
      ≤ ((Real.sqrt μ)⁻¹ * Real.sqrt (∫ x in (0:ℝ)..1, h x ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / μ * ∫ x in (0:ℝ)..1, h x ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hμ.le, Real.sq_sqrt hX]; ring

/-- `‖g'‖² ≤ C (‖h'‖² + ‖h‖²)` -/
lemma int_g1_sq_le {h h1 : ℝ → ℝ} (hh : Continuous h) (hh1 : ContinuousOn h1 (Icc 0 1)) :
    ∫ s in (0:ℝ)..(meanClock M M').S, gtw1 M M' h h1 s ^ 2 ≤
      2 / Real.sqrt μ * ((1 / μ) ^ 2 * (∫ x in (0:ℝ)..1, h1 x ^ 2) +
        (D1bar μ Q / μ ^ 2) ^ 2 * ∫ x in (0:ℝ)..1, h x ^ 2) := by
  have hμ := hZ.hμ
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have e : ∫ x in (0:ℝ)..1, gtw1 M M' h h1 ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x =
      ∫ s in (0:ℝ)..(meanClock M M').S, gtw1 M M' h h1 s ^ 2 :=
    Clock.integral_r_real_on (meanClock M M') (G := fun s => gtw1 M M' h h1 s ^ 2)
      ((gtw1_continuousOn M M' hh hh1).pow 2)
  have hF : ContinuousOn (fun x => ((h1 x * Jx M M' x + h x * Jx1 M M' x) *
      ((meanClock M M').ρ x)⁻¹) ^ 2 * (meanClock M M').ρ x) (Icc 0 1) :=
    ((((hh1.mul (Jx_continuous M M').continuousOn).add
      (hh.mul (Jx1_continuous M M')).continuousOn).mul
      ((meanClock M M').hc.inv₀ fun x => ((meanClock M M').hpos x).ne').continuousOn).pow 2).mul
      (meanClock M M').hc.continuousOn
  have hi1 : IntervalIntegrable (fun x => h1 x ^ 2) volume 0 1 :=
    (hh1.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x => h x ^ 2) volume 0 1 := (hh.pow 2).intervalIntegrable _ _
  have hG : IntervalIntegrable (fun x => 2 / Real.sqrt μ * ((1 / μ) ^ 2 * h1 x ^ 2 +
      (D1bar μ Q / μ ^ 2) ^ 2 * h x ^ 2)) volume 0 1 :=
    ((hi1.const_mul _).add (hi2.const_mul _)).const_mul _
  rw [← e]
  calc ∫ x in (0:ℝ)..1, gtw1 M M' h h1 ((meanClock M M').r x) ^ 2 * (meanClock M M').ρ x
      = ∫ x in (0:ℝ)..1, ((h1 x * Jx M M' x + h x * Jx1 M M' x) *
          ((meanClock M M').ρ x)⁻¹) ^ 2 * (meanClock M M').ρ x :=
        intervalIntegral.integral_congr fun x _ => by simp only [gtw1_r]
    _ ≤ ∫ x in (0:ℝ)..1, 2 / Real.sqrt μ * ((1 / μ) ^ 2 * h1 x ^ 2 +
          (D1bar μ Q / μ ^ 2) ^ 2 * h x ^ 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hF.intervalIntegrable_of_Icc zero_le_one) hG fun x hx => ?_
        have hρ := (meanClock M M').hpos x
        have hρs := ρ_ge hZ hZ' x
        have hJ := Jx_le hZ hZ' x
        have hJ1 := Jx1_le hZ hZ' hx
        have t1 : (h1 x * Jx M M' x) ^ 2 ≤ (1 / μ) ^ 2 * h1 x ^ 2 := by
          rw [mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_le.1 hJ]) (abs_le.1 hJ).2)
            (sq_nonneg _)
        have t2 : (h x * Jx1 M M' x) ^ 2 ≤ (D1bar μ Q / μ ^ 2) ^ 2 * h x ^ 2 := by
          rw [mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [abs_le.1 hJ1]) (abs_le.1 hJ1).2) (sq_nonneg _)
        have t3 : (h1 x * Jx M M' x + h x * Jx1 M M' x) ^ 2 ≤
            2 * ((1 / μ) ^ 2 * h1 x ^ 2 + (D1bar μ Q / μ ^ 2) ^ 2 * h x ^ 2) := by
          nlinarith [sq_nonneg (h1 x * Jx M M' x - h x * Jx1 M M' x)]
        have t4 : ((meanClock M M').ρ x)⁻¹ ≤ (Real.sqrt μ)⁻¹ := inv_anti₀ hs hρs
        have e5 : ((h1 x * Jx M M' x + h x * Jx1 M M' x) * ((meanClock M M').ρ x)⁻¹) ^ 2 *
            (meanClock M M').ρ x = (h1 x * Jx M M' x + h x * Jx1 M M' x) ^ 2 *
              ((meanClock M M').ρ x)⁻¹ := by
          field_simp
        rw [e5]
        have t0 : 0 ≤ (1 / μ) ^ 2 * h1 x ^ 2 + (D1bar μ Q / μ ^ 2) ^ 2 * h x ^ 2 := by positivity
        calc (h1 x * Jx M M' x + h x * Jx1 M M' x) ^ 2 * ((meanClock M M').ρ x)⁻¹
            ≤ 2 * ((1 / μ) ^ 2 * h1 x ^ 2 + (D1bar μ Q / μ ^ 2) ^ 2 * h x ^ 2) *
                (Real.sqrt μ)⁻¹ :=
              mul_le_mul t3 t4 (inv_pos.2 hρ).le (by linarith)
          _ = _ := by ring
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (hi1.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]

end bounds

end PaperVerify.IM2

#print axioms PaperVerify.IM2.int_h_sq_le
#print axioms PaperVerify.IM2.int_abs_g_sq_le
#print axioms PaperVerify.IM2.int_g1_sq_le
