import PaperVerify.RLMRemUw

/-! # thm:rem — Step 4 (the middle term), algebraic form

Instead of the double power series of the paper we use the `k`-independent real number
`z̄ = (ν̃-ν)/(2ν)`, `z̄(1+z̄) = h/(4ν²)`, and the identity
`(z-z̄)(1+z+z̄) = (ζ-ζ̄) + χ(1+z)`, which gives
`|4p²/P² - 4ν²/(ν+ν̃)²| ≤ C(|h|/|k| + |u_w|)` once `N₁(h)` is small. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

/-- the algebraic core -/
lemma inv_sq_diff_le {z zb ζ ζb χ : ℂ} (h1 : z * (1 + z) = ζ + χ * (1 + z))
    (h2 : zb * (1 + zb) = ζb) (hz : ‖z‖ ≤ 1 / 4) (hzb : ‖zb‖ ≤ 1 / 4) :
    ‖1 / (1 + z) ^ 2 - 1 / (1 + zb) ^ 2‖ ≤ 16 * (‖ζ - ζb‖ + 2 * ‖χ‖) := by
  have n1 : 3 / 4 ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z); simp at this; linarith
  have n2 : 3 / 4 ≤ ‖1 + zb‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-zb); simp at this; linarith
  have n3 : 1 / 2 ≤ ‖1 + z + zb‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(z + zb))
    have h4 : ‖z + zb‖ ≤ 1 / 2 := (norm_add_le _ _).trans (by linarith)
    simp only [norm_one, sub_neg_eq_add, norm_neg] at this
    rw [add_assoc]; linarith
  have n4 : ‖1 + z‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by simp; linarith)
  have n5 : ‖2 + z + zb‖ ≤ 5 / 2 := by
    calc ‖2 + z + zb‖ ≤ ‖(2:ℂ) + z‖ + ‖zb‖ := norm_add_le _ _
      _ ≤ ‖(2:ℂ)‖ + ‖z‖ + ‖zb‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 5 / 2 := by simp; linarith
  have hz0 : (1 + z) ≠ 0 := fun h => by rw [h, norm_zero] at n1; linarith
  have hzb0 : (1 + zb) ≠ 0 := fun h => by rw [h, norm_zero] at n2; linarith
  have hs0 : (1 + z + zb) ≠ 0 := fun h => by rw [h, norm_zero] at n3; linarith
  -- `z - z̄`
  have key : (z - zb) * (1 + z + zb) = (ζ - ζb) + χ * (1 + z) := by linear_combination h1 - h2
  have hd : ‖z - zb‖ ≤ 2 * (‖ζ - ζb‖ + 5 / 4 * ‖χ‖) := by
    have e : z - zb = ((ζ - ζb) + χ * (1 + z)) / (1 + z + zb) := by
      rw [← key]; field_simp
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    calc ‖(ζ - ζb) + χ * (1 + z)‖ ≤ ‖ζ - ζb‖ + ‖χ‖ * ‖1 + z‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖ζ - ζb‖ + ‖χ‖ * (5 / 4) := by gcongr
      _ = 2 * (‖ζ - ζb‖ + 5 / 4 * ‖χ‖) * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have e : 1 / (1 + z) ^ 2 - 1 / (1 + zb) ^ 2 =
      (zb - z) * (2 + z + zb) / ((1 + z) ^ 2 * (1 + zb) ^ 2) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev]
  have hden : (3 / 4) ^ 2 * (3 / 4) ^ 2 ≤ ‖1 + z‖ ^ 2 * ‖1 + zb‖ ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) n1 2) (pow_le_pow_left₀ (by norm_num) n2 2)
      (by norm_num) (by positivity)
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
  have hχ := norm_nonneg χ
  have hζ := norm_nonneg (ζ - ζb)
  calc ‖z - zb‖ * ‖2 + z + zb‖ ≤ (2 * (‖ζ - ζb‖ + 5 / 4 * ‖χ‖)) * (5 / 2) :=
        mul_le_mul hd n5 (norm_nonneg _) (by positivity)
    _ ≤ 16 * (‖ζ - ζb‖ + 2 * ‖χ‖) * ((3 / 4) ^ 2 * (3 / 4) ^ 2) := by nlinarith
    _ ≤ _ := by gcongr

variable {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q)

omit hZ hZ' in
lemma abs_hd_le_N1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |hd M M' x| ≤ N1 M M' := by
  have hF : ∫ s in x..1, hd1 M M' s = hd M M' 1 - hd M M' x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_hd M M' s)
      ((continuous_hd1 M M').intervalIntegrable _ _)
  rw [hd_one, zero_sub] at hF
  have h1 : |hd M M' x| = |∫ s in x..1, hd1 M M' s| := by rw [hF, abs_neg]
  rw [h1]
  calc |∫ s in x..1, hd1 M M' s| ≤ ∫ s in x..1, |hd1 M M' s| :=
        intervalIntegral.abs_integral_le_integral_abs hx.2
    _ ≤ ∫ s in x..1, (|hd1 M M' s| + |hd M M' s|) :=
        intervalIntegral.integral_mono_on hx.2 ((continuous_hd1 M M').abs.intervalIntegrable _ _)
          (intervalIntegrable_N1 M M' x 1) fun s _ => by linarith [abs_nonneg (hd M M' s)]
    _ ≤ N1 M M' := intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
          (Eventually.of_forall fun s => by positivity) (intervalIntegrable_N1 M M' 0 1)

omit hZ hZ' in
lemma N1_nonneg : 0 ≤ N1 M M' := intervalIntegral.integral_nonneg zero_le_one fun s _ => by positivity

/-- `|u| ≤ C_u N₁` -/
noncomputable def Cu (μ Q : ℝ) : ℝ := 1 / alP μ Q + Med.Ebar μ Q * (Med.Ebar μ Q / μ * CdHP μ Q)

include hZ hZ'

lemma Cu_nonneg : 0 ≤ Cu μ Q := by
  have := alP_pos hZ hZ'; have := H1bar_nonneg hZ; have := hZ.hQ; have := hZ.hμ
  unfold Cu CdHP Med.Ebar; positivity

lemma u_norm_le {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖udiff M.q M'.q k x‖ ≤ Cu μ Q * N1 M M' := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hα := alP_pos hZ hZ'
  have hP : alP μ Q ≤ ‖PP M M' k x‖ := PP_norm_ge hZ hZ' hk0 hx
  rw [u_decomp_phys hZ hZ' hk0 hx]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(hd M M' x : ℂ) / PP M M' k x‖ ≤ 1 / alP μ Q * N1 M M' := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (lt_of_lt_of_le hα hP)]
    calc |hd M M' x| ≤ N1 M M' := abs_hd_le_N1 hx
      _ = 1 / alP μ Q * N1 M M' * alP μ Q := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by have := N1_nonneg (M := M) (M' := M'); positivity)
  have h2 := uw_norm_le hZ hZ' hk hx
  calc _ ≤ 1 / alP μ Q * N1 M M' + Med.Ebar μ Q * (Med.Ebar μ Q / μ * CdHP μ Q * N1 M M') :=
        add_le_add h1 h2
    _ = _ := by unfold Cu; ring

/-- the constant of `|h/(4p²) - h/(4ν²)| ≤ C_ζ |h|/|k|` -/
noncomputable def Czeta (μ Q : ℝ) : ℝ :=
  Med.Hbar μ Q * (2 * Med.Nbar Q + Med.Hbar μ Q) / (4 * (μ / Med.Ebar μ Q) ^ 2 * μ)

/-- the constant of the middle-term estimate -/
noncomputable def Cmid (μ Q : ℝ) : ℝ := 16 * (Czeta μ Q + Med.Ebar μ Q / μ)

/-- **Step 4, pointwise**: for `N₁(h)` small, `|4p²/P² - 4ν²/Σ²| ≤ C(|h|/|k| + |u_w|)`. -/
theorem mid_pt {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs1 : N1 M M' ≤ μ) (hs2 : Cu μ Q * N1 M M' ≤ μ / (2 * Med.Ebar μ Q)) :
    ‖4 * imp M.q k x ^ 2 / PP M M' k x ^ 2 - 4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2‖ ≤
      Cmid μ Q * (|hd M M' x| / |k| + ‖uw M M' k x‖) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := by linarith
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  set p := imp M.q k x
  set u := udiff M.q M'.q k x
  have hPu : PP M M' k x = u + 2 * p := by simp only [PP, u, p, udiff]; ring
  have hpre : μ / Med.Ebar μ Q ≤ p.re := Med.imp_re_ge M hZ hk0 hx
  have hpn : μ / Med.Ebar μ Q ≤ ‖p‖ := hpre.trans (Complex.re_le_norm _)
  have hpE : 0 < μ / Med.Ebar μ Q := by positivity
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hpn; linarith
  have hP0 := PP_ne hZ hZ' hk0 hx
  have hν := M.nu_pos x
  have hν' := M'.nu_pos x
  have hνc : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hS : 0 < Sg M M' x := by simp only [Sg]; linarith
  have hSc : (Sg M M' x : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hν2 : (nu M.q x) ^ 2 = 1 + M.q x := by
    rw [M.nu_eq_w2, ← pow_mul]; exact M.w_pow4 x
  have hν2' : (nu M'.q x) ^ 2 = 1 + M'.q x := by
    rw [M'.nu_eq_w2, ← pow_mul]; exact M'.w_pow4 x
  -- the variables
  set z : ℂ := u / (2 * p)
  set zb : ℂ := Complex.ofReal ((nu M'.q x - nu M.q x) / (2 * nu M.q x))
  set ζ : ℂ := (hd M M' x : ℂ) / (4 * p ^ 2)
  set ζb : ℂ := (hd M M' x : ℂ) / (4 * (nu M.q x : ℂ) ^ 2)
  set χ : ℂ := uw M M' k x / (2 * p)
  have hdec := u_decomp_phys hZ hZ' hk0 hx
  have hPne : u + 2 * p ≠ 0 := hPu ▸ hP0
  have hd' : (hd M M' x : ℂ) = (u - uw M M' k x) * (u + 2 * p) := by
    have e : u - uw M M' k x = (hd M M' x : ℂ) / PP M M' k x := by
      rw [show u = (hd M M' x : ℂ) / PP M M' k x + uw M M' k x from hdec]; ring
    rw [e, hPu]; field_simp
  have h1 : z * (1 + z) = ζ + χ * (1 + z) := by
    simp only [z, ζ, χ]; rw [hd']; field_simp; ring
  have h2 : zb * (1 + zb) = ζb := by
    simp only [zb, ζb, hd]
    push_cast
    have : ((M'.q x : ℝ) : ℂ) - (M.q x : ℂ) = (nu M'.q x : ℂ) ^ 2 - (nu M.q x : ℂ) ^ 2 := by
      have e1 : ((nu M'.q x : ℝ) : ℂ) ^ 2 = ((1 + M'.q x : ℝ) : ℂ) := by rw [← hν2']; push_cast; ring
      have e2 : ((nu M.q x : ℝ) : ℂ) ^ 2 = ((1 + M.q x : ℝ) : ℂ) := by rw [← hν2]; push_cast; ring
      rw [e1, e2]; push_cast; ring
    rw [this]; field_simp; ring
  -- smallness
  have hun := u_norm_le hZ hZ' hk hx
  have hz : ‖z‖ ≤ 1 / 4 := by
    simp only [z, norm_div, norm_mul, show ‖(2:ℂ)‖ = 2 by simp]
    rw [div_le_iff₀ (by positivity)]
    calc ‖u‖ ≤ μ / (2 * Med.Ebar μ Q) := hun.trans hs2
      _ = 1 / 4 * (2 * (μ / Med.Ebar μ Q)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hhd := abs_hd_le_N1 (M := M) (M' := M') hx
  have hzb : ‖zb‖ ≤ 1 / 4 := by
    simp only [zb, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : nu M'.q x - nu M.q x = hd M M' x / Sg M M' x := by
      simp only [hd, Sg]; field_simp
      have := hν2; have := hν2'; nlinarith
    rw [hdiff, abs_div, abs_div, abs_of_pos hS, abs_of_pos (by positivity : 0 < 2 * nu M.q x)]
    have hS2 := Sg_ge hZ hZ' x
    have hn2 := hZ.nu_ge x
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    rw [div_div, div_le_iff₀ (by positivity)]
    calc |hd M M' x| ≤ μ := hhd.trans hs1
      _ = 1 / 4 * (2 * Real.sqrt μ * (2 * Real.sqrt μ)) := by nlinarith
      _ ≤ _ := by gcongr
  have hmain := inv_sq_diff_le h1 h2 hz hzb
  -- identify the two sides
  have l1 : 1 / (1 + z) ^ 2 = 4 * p ^ 2 / PP M M' k x ^ 2 := by
    have e : 1 + u / (2 * p) = (u + 2 * p) / (2 * p) := by field_simp; ring
    simp only [z]; rw [e, hPu, div_pow, one_div_div]; ring
  have l2 : 1 / (1 + zb) ^ 2 = 4 * (nu M.q x : ℂ) ^ 2 / (Sg M M' x : ℂ) ^ 2 := by
    simp only [zb, Sg]; push_cast; field_simp; ring
  rw [← l1, ← l2]
  refine hmain.trans ?_
  -- the bounds for `ζ - ζ̄` and `χ`
  have hpν := Med.imp_sub_nu_le M hZ hk0 hx
  have hH := Hbar_nonneg hZ
  have hN := Med.Nbar_pos hZ.hQ
  have hpnu : ‖p + nu M.q x‖ ≤ 2 * Med.Nbar Q + Med.Hbar μ Q := by
    calc ‖p + nu M.q x‖ = ‖(p - nu M.q x) + 2 * (nu M.q x : ℂ)‖ := by ring_nf
      _ ≤ ‖p - nu M.q x‖ + ‖2 * (nu M.q x : ℂ)‖ := norm_add_le _ _
      _ ≤ Med.Hbar μ Q + 2 * Med.Nbar Q := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν,
            show ‖(2:ℂ)‖ = 2 by simp]
          have := hZ.nu_le x
          have := hpν.trans (div_le_self hH hk)
          linarith
      _ = _ := by ring
  have hζ : ‖ζ - ζb‖ ≤ Czeta μ Q * (|hd M M' x| / |k|) := by
    have e : ζ - ζb = (hd M M' x : ℂ) * ((nu M.q x - p) * (nu M.q x + p)) / (4 * p ^ 2 * (nu M.q x : ℂ) ^ 2) := by
      simp only [ζ, ζb]; field_simp; ring
    rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
      norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν,
      show ‖(4:ℂ)‖ = 4 by simp]
    have hden : 4 * (μ / Med.Ebar μ Q) ^ 2 * μ ≤ 4 * ‖p‖ ^ 2 * nu M.q x ^ 2 := by
      have := hZ.lb x
      gcongr; rw [hν2]; exact this
    have hnum : ‖(nu M.q x : ℂ) - p‖ * ‖(nu M.q x : ℂ) + p‖ ≤
        Med.Hbar μ Q / |k| * (2 * Med.Nbar Q + Med.Hbar μ Q) := by
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · rw [norm_sub_rev]; exact hpν
      · rw [add_comm]; exact hpnu
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
    calc |hd M M' x| * (‖(nu M.q x : ℂ) - p‖ * ‖(nu M.q x : ℂ) + p‖)
        ≤ |hd M M' x| * (Med.Hbar μ Q / |k| * (2 * Med.Nbar Q + Med.Hbar μ Q)) :=
          mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
      _ = Czeta μ Q * (|hd M M' x| / |k|) * (4 * (μ / Med.Ebar μ Q) ^ 2 * μ) := by
          unfold Czeta; field_simp
      _ ≤ _ := by
          have : 0 ≤ Czeta μ Q := by unfold Czeta; positivity
          gcongr
  have hχ : ‖χ‖ ≤ Med.Ebar μ Q / μ / 2 * ‖uw M M' k x‖ := by
    simp only [χ, norm_div, norm_mul, show ‖(2:ℂ)‖ = 2 by simp]
    rw [div_le_iff₀ (by positivity)]
    calc ‖uw M M' k x‖ = Med.Ebar μ Q / μ / 2 * ‖uw M M' k x‖ * (2 * (μ / Med.Ebar μ Q)) := by
          field_simp
      _ ≤ _ := by gcongr
  have hCz : 0 ≤ Czeta μ Q := by unfold Czeta; positivity
  calc 16 * (‖ζ - ζb‖ + 2 * ‖χ‖) ≤ 16 * (Czeta μ Q * (|hd M M' x| / |k|) +
        2 * (Med.Ebar μ Q / μ / 2 * ‖uw M M' k x‖)) := by gcongr
    _ ≤ Cmid μ Q * (|hd M M' x| / |k| + ‖uw M M' k x‖) := by
        unfold Cmid
        have : 0 ≤ |hd M M' x| / |k| := by positivity
        have : 0 ≤ ‖uw M M' k x‖ := norm_nonneg _
        have : 0 ≤ Med.Ebar μ Q / μ := by positivity
        nlinarith

end PaperVerify.RLM
