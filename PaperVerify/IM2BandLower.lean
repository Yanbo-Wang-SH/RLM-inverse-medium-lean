import PaperVerify.IM2Lower1

/-! # thm:bandlower, `s = 4`

`q = 0`, `h_K = c K^{-4} b(x) cos(4Kx)` with `b ∈ C⁴` vanishing outside `(0,1)`.  For `K ≥ K₀`:
`h_K ∈ Z` (ball of radius `R` about `0` in `H⁴`, `1 + q ≥ μ`), `‖h_K‖_{H⁴} ≤ C`,
`‖h_K‖₂ ≥ c₁ K^{-4}`, and on `0 < k ≤ K` both `|DF(0)h_K(k)|` and `|F(h_K)(k) - F(0)(k)|`
are `≤ C K^{-5}`.  Consequently the factor `K^{-4}` in thm:sharp cannot be replaced by
`ε(K) K^{-4}` with `ε(K) → 0`, even with the sup norm of the data on `(0,K]`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma int_sq_le_const {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ C) : ∫ x in (0:ℝ)..1, g x ^ 2 ≤ C ^ 2 := by
  have := intervalIntegral.integral_mono_on zero_le_one (f := fun x => g x ^ 2)
    (g := fun _ => C ^ 2) ((hg.pow 2).intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume))
    (fun x hx => by
      have := abs_le.1 (h x hx)
      exact sq_le_sq' this.1 this.2)
  simpa using this

section family

variable {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)

/-- `h_K = a b cos(4K·)` -/
noncomputable def osc (b : ℝ → ℝ) (a K : ℝ) (y : ℝ) : ℝ := a * (b y * Real.cos (4 * K * y))

include hb in
lemma osc_contDiff (a K : ℝ) : ContDiff ℝ 4 (osc b a K) :=
  contDiff_const.mul (hb.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

include h0 in
lemma osc_zero (a K : ℝ) : ∀ t, t ∉ Ioo (0:ℝ) 1 → osc b a K t = 0 := fun t ht => by
  simp [osc, h0 t ht]

include hb in
lemma osc_iter_le {B c K : ℝ} (hB : ∀ i ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B)
    (hc : 0 ≤ c) (hK : 1 ≤ K) {j : ℕ} (hj : j ≤ 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (osc b (c / K ^ 4) K) x| ≤ 4096 * c * B := by
  have hK0 : 0 < K := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num) x hx)
  have e : iteratedDeriv j (osc b (c / K ^ 4) K) x =
      c / K ^ 4 * iteratedDeriv j (fun y => b y * Real.cos (4 * K * y)) x :=
    iteratedDeriv_const_mul_field (c / K ^ 4) (fun y => b y * Real.cos (4 * K * y))
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / K ^ 4)]
  have h := iter_prod_le hb (lam := 4 * K) (by linarith) (fun i hi => hB i hi x hx) hj
  have e1 : (2:ℝ) ^ j ≤ 16 := by
    calc (2:ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
      _ = 16 := by norm_num
  have e2 : (4 * K) ^ j ≤ 256 * K ^ 4 := by
    calc (4 * K) ^ j ≤ (4 * K) ^ 4 := pow_le_pow_right₀ (by linarith) hj
      _ = 256 * K ^ 4 := by ring
  have e3 : 2 ^ j * B * (4 * K) ^ j ≤ 16 * B * (256 * K ^ 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right e1 hB0) e2 (by positivity) (by positivity)
  calc c / K ^ 4 * |iteratedDeriv j (fun y => b y * Real.cos (4 * K * y)) x|
      ≤ c / K ^ 4 * (16 * B * (256 * K ^ 4)) :=
        mul_le_mul_of_nonneg_left (h.trans e3) (by positivity)
    _ = 4096 * c * B := by field_simp; ring

end family

lemma no_o_arith {c1 C Cs K e N S L : ℝ} (_hc1 : 0 < c1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hL : c1 / K ^ 4 ≤ L) (hN0 : 0 ≤ N) (hN : N ≤ C) (hS : S = C / K ^ 5)
    (H : L ≤ Cs * S + e / K ^ 4 * N) (he : |e| * (C + 1) < c1 / 2)
    (hCs : |Cs| * (C + 1) < c1 / 2 * K) : False := by
  have hK0 : 0 < K := by linarith
  have h4 : K ^ 4 ≠ 0 := pow_ne_zero 4 hK0.ne'
  have h5 : K ^ 5 ≠ 0 := pow_ne_zero 5 hK0.ne'
  rw [hS] at H
  have h := mul_le_mul_of_nonneg_right (hL.trans H) (pow_pos hK0 5).le
  have e1 : c1 / K ^ 4 * K ^ 5 = c1 * K := by
    rw [div_mul_eq_mul_div, div_eq_iff h4]; ring
  have e2 : (Cs * (C / K ^ 5) + e / K ^ 4 * N) * K ^ 5 = Cs * C + e * N * K := by
    have a : Cs * (C / K ^ 5) * K ^ 5 = Cs * C := by rw [mul_assoc, div_mul_cancel₀ _ h5]
    have b : e / K ^ 4 * N * K ^ 5 = e * N * K := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff h4]; ring
    rw [add_mul, a, b]
  rw [e1, e2] at h
  have t1 : e * N ≤ |e| * (C + 1) := by
    nlinarith [le_abs_self e, abs_nonneg e, mul_nonneg (abs_nonneg e) hN0,
      mul_le_mul_of_nonneg_left hN (abs_nonneg e),
      mul_le_mul_of_nonneg_right (le_abs_self e) hN0]
  have t2 : Cs * C ≤ |Cs| * (C + 1) := by
    nlinarith [le_abs_self Cs, abs_nonneg Cs, mul_le_mul_of_nonneg_right (le_abs_self Cs) hC]
  have t3 := mul_le_mul_of_nonneg_right t1 hK0.le
  have t4 := mul_lt_mul_of_pos_right he hK0
  nlinarith

/-- **thm:bandlower** (`s = 4`), the example. -/
theorem bandlower_example_H4 {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hR : 0 < R) {b : ℝ → ℝ}
    (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)
    (hβ : 0 < ∫ x in (0:ℝ)..1, b x ^ 2) :
    ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : MedH4,
      M.InZH4 μ ref0 R ∧
      c1 / K ^ 4 ≤ L2d M.toMed (med0 hμ hμ1.le).toMed ∧
      (diffData (med0 hμ hμ1.le) M).N4 ≤ C ^ 2 ∧
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ C / K ^ 5) ∧
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ C / K ^ 5) := by
  obtain ⟨B, hB0, hB⟩ := exists_B hb
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ∫ x in (0:ℝ)..1, b x ^ 2 := ⟨_, rfl⟩
  rw [← hβdef] at hβ
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 - μ) (R / 3) / (4096 * (B + 1)) := ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / 3) := lt_min (by linarith) (by positivity)
  have hD : 0 < 4096 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD
  have hcD : c * (4096 * (B + 1)) = min (1 - μ) (R / 3) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD.ne'
  have hcB1 : 4096 * c * B ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / 3); nlinarith
  have hcB2 : 4096 * c * B ≤ R / 3 := by
    have := min_le_right (1 - μ) (R / 3); nlinarith
  have hcB0 : 0 ≤ 4096 * c * B := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Qr ref0 R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (Med.Ebar μ Q ^ 2 / μ) ^ 3 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  refine ⟨c * Real.sqrt β / 2, 3 * (4096 * c * B) + Cr * (c * B) ^ 2 + c * B,
    max 1 (B ^ 2 / (2 * β)), by positivity, by positivity, le_max_left _ _, ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hKβ : B ^ 2 / (4 * K) ≤ β / 2 := by
    have h1 : B ^ 2 / (2 * β) ≤ K := (le_max_right _ _).trans hK
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / K ^ 4 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ c := by
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hK1 (n := 4)]
  -- pointwise bounds
  have hI : ∀ j ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j (osc b a K) x| ≤ 4096 * c * B :=
    fun j hj x hx => by rw [ha]; exact osc_iter_le hb hB hc.le hK1 hj hx
  have hbB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B := fun x hx => by
    have := hB 0 (by norm_num) x hx
    rwa [iteratedDeriv_zero] at this
  have hoB : ∀ x, |osc b a K x| ≤ a * B := fun x => by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · unfold osc
      rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      have h1 := hbB x (Ioo_subset_Icc_self hx)
      have h2 := Real.abs_cos_le_one (4 * K * x)
      have : |b x| * |Real.cos (4 * K * x)| ≤ B * 1 := mul_le_mul h1 h2 (abs_nonneg _) hB0
      nlinarith
    · rw [osc_zero h0 a K x hx, abs_zero]; positivity
  have hlb : ∀ x, μ ≤ 1 + osc b a K x := fun x => by
    have h1 := (abs_le.1 (hoB x)).1
    have h2 : a * B ≤ c * B := mul_le_mul_of_nonneg_right hac hB0
    nlinarith
  have hf := osc_contDiff hb a K
  obtain ⟨M, hM⟩ : ∃ M : MedH4, M = smoothMed (osc b a K) hf (osc_zero h0 a K) hμ hlb :=
    ⟨_, rfl⟩
  have i0 := int_sq_le_const hf.continuous (fun x hx => by
    have := hI 0 (by norm_num) x hx; rwa [iteratedDeriv_zero] at this)
  have i1 := int_sq_le_const (cont_iter hf 1 (by norm_num)) (hI 1 (by norm_num))
  have i2 := int_sq_le_const (cont_iter hf 2 (by norm_num)) (hI 2 (by norm_num))
  have i3 := int_sq_le_const (cont_iter hf 3 (by norm_num)) (hI 3 (by norm_num))
  have i4 := int_sq_le_const (cont_iter hf 4 (by norm_num)) (hI 4 (by norm_num))
  have hsum : (∫ x in (0:ℝ)..1, osc b a K x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 1 (osc b a K) x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 2 (osc b a K) x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 3 (osc b a K) x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 4 (osc b a K) x ^ 2) ≤ 5 * (4096 * c * B) ^ 2 := by
    linarith
  have hZM : M.InZH4 μ ref0 R := by
    refine ⟨hμ, fun x => by rw [hM]; exact hlb x, ?_⟩
    rw [hM]
    show H4sq (fun x => osc b a K x - 0) (fun x => iteratedDeriv 1 (osc b a K) x - 0)
      (fun x => iteratedDeriv 2 (osc b a K) x - 0) (fun x => iteratedDeriv 3 (osc b a K) x - 0)
      (fun x => iteratedDeriv 4 (osc b a K) x - 0) ≤ R ^ 2
    simp only [sub_zero]
    unfold H4sq
    nlinarith
  have hZ0 : (med0 hμ hμ1.le).InZH4 μ ref0 R := by
    refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
    show H4sq (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0)
      (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0) ≤ R ^ 2
    unfold H4sq
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, add_zero]
    positivity
  have hDF : ∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) (osc b a K) k‖ ≤ c * B / K ^ 5 := fun k hk => by
    have := DF_osc_le hb h0 (hB 2 (by norm_num)) ha0 hK1 hk.1 hk.2
    refine this.trans ?_
    rw [ha, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hc.le hB0) (pow_pos hK0 5).le]
  refine ⟨M, hZM, ?_, ?_, ?_, ?_⟩
  · -- L² lower bound
    rw [hM]
    show c * Real.sqrt β / 2 / K ^ 4 ≤ Real.sqrt (∫ x in (0:ℝ)..1, (osc b a K x - 0) ^ 2)
    simp only [sub_zero]
    have hd1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B := fun x hx => by
      have := hB 1 (by norm_num) x hx
      rwa [iteratedDeriv_one] at this
    have h := L2_osc_ge hb h0 hbB hd1 a (lam := 4 * K) (by positivity)
    rw [← hβdef] at h
    have h' : a ^ 2 / 2 * (β / 2) ≤ ∫ x in (0:ℝ)..1, osc b a K x ^ 2 := by
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : c * Real.sqrt β / 2 / K ^ 4 = Real.sqrt (a ^ 2 / 2 * (β / 2)) := by
      rw [show a ^ 2 / 2 * (β / 2) = (a / 2) ^ 2 * β by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), ha]
      ring
    rw [e]
    exact Real.sqrt_le_sqrt h'
  · -- H⁴ norm
    rw [hM]
    unfold PaperVerify.Interp.Data.N4
    show (∫ x in (0:ℝ)..1, (osc b a K x - 0) ^ 2) +
      (∫ x in (0:ℝ)..1, (iteratedDeriv 1 (osc b a K) x - 0) ^ 2) +
      (∫ x in (0:ℝ)..1, (iteratedDeriv 2 (osc b a K) x - 0) ^ 2) +
      (∫ x in (0:ℝ)..1, (iteratedDeriv 3 (osc b a K) x - 0) ^ 2) +
      (∫ x in (0:ℝ)..1, (iteratedDeriv 4 (osc b a K) x - 0) ^ 2) ≤ _
    simp only [sub_zero]
    have hpos : 0 ≤ Cr * (c * B) ^ 2 + c * B := by positivity
    nlinarith
  · intro k hk
    rw [hM]
    show ‖DF (fun _ => 0) (osc b a K) k‖ ≤ _
    refine (hDF k hk).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ Cr * (c * B) ^ 2 := by positivity
    nlinarith
  · intro k hk
    have hz0 : (med0 hμ hμ1.le).InZ μ Q := by rw [hQ]; exact MedH4.InZH4.toInZ _ hZ0
    have hzM : M.InZ μ Q := by rw [hQ]; exact MedH4.InZH4.toInZ _ hZM
    have hrem := Rem_le_cubic hz0 hzM (k := k) hk.1.ne'
    rw [← hCr] at hrem
    have hhd : hd (med0 hμ hμ1.le).toMed M.toMed = osc b a K := by
      funext x; rw [hM]; show osc b a K x - 0 = osc b a K x; ring
    have hL1 : ∫ t in (0:ℝ)..1, |hd (med0 hμ hμ1.le).toMed M.toMed t| ≤ a * B := by
      rw [hhd]
      have := intervalIntegral.integral_mono_on zero_le_one (f := fun x => |osc b a K x|)
        (g := fun _ => a * B) (hf.continuous.abs.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume))
        (fun x _ => hoB x)
      simpa using this
    have hL0 : 0 ≤ ∫ t in (0:ℝ)..1, |hd (med0 hμ hμ1.le).toMed M.toMed t| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have hk3 : |k| ^ 3 ≤ K ^ 3 := by
      rw [abs_of_pos hk.1]; exact pow_le_pow_left₀ hk.1.le hk.2 3
    have hrem2 : ‖Rem (med0 hμ hμ1.le).toMed M.toMed k‖ ≤ K ^ 3 * Cr * (a * B) ^ 2 := by
      refine hrem.trans ?_
      have hsq : (∫ t in (0:ℝ)..1, |hd (med0 hμ hμ1.le).toMed M.toMed t|) ^ 2 ≤ (a * B) ^ 2 :=
        pow_le_pow_left₀ hL0 hL1 2
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk3 hCr0) hsq (sq_nonneg _) (by positivity)
    have hsplit : Fdat M.q k - Fdat (fun _ => 0) k =
        Rem (med0 hμ hμ1.le).toMed M.toMed k + DF (fun _ => 0) (osc b a K) k := by
      rw [← hhd]
      show _ = Fdat M.q k - Fdat (fun _ => 0) k -
        DF (fun _ => 0) (hd (med0 hμ hμ1.le).toMed M.toMed) k +
        DF (fun _ => 0) (hd (med0 hμ hμ1.le).toMed M.toMed) k
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have e3 : K ^ 3 * Cr * (a * B) ^ 2 ≤ Cr * (c * B) ^ 2 / K ^ 5 := by
      rw [ha, le_div_iff₀ (by positivity)]
      have : K ^ 3 * Cr * (c / K ^ 4 * B) ^ 2 * K ^ 5 = Cr * (c * B) ^ 2 := by
        field_simp
      rw [this]
    have e4 : Cr * (c * B) ^ 2 / K ^ 5 + c * B / K ^ 5 ≤
        (3 * (4096 * c * B) + Cr * (c * B) ^ 2 + c * B) / K ^ 5 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (add_le_add (hrem2.trans e3) (hDF k hk)).trans e4

/-- a nonzero bump function vanishing outside `(0,1)` -/
lemma exists_bump : ∃ b : ℝ → ℝ, ContDiff ℝ 4 b ∧ (∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) ∧
    0 < ∫ x in (0:ℝ)..1, b x ^ 2 := by
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, fun t ht => ?_, ?_⟩
  · apply f.zero_of_le_dist
    show (1/2:ℝ) ≤ dist t (1/2)
    rw [Real.dist_eq]
    by_contra hlt
    push_neg at hlt
    rw [abs_lt] at hlt
    exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((f.continuous.pow 2).intervalIntegrable 0 1) (fun x hx => ?_) zero_lt_one
    have : 0 < f x := f.pos_of_mem_ball (by
      show dist x (1/2) < 1/2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    positivity

lemma no_o_gen {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (D : MedH4 → ℝ → ℂ)
    (hD : ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : MedH4,
      M.InZH4 μ ref0 R ∧ c1 / K ^ 4 ≤ L2d M.toMed (med0 hμ hμ1.le).toMed ∧
      (diffData (med0 hμ hμ1.le) M).N4 ≤ C ^ 2 ∧ ∀ k ∈ Ioc 0 K, ‖D M k‖ ≤ C / K ^ 5) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedH4,
      M.InZH4 μ ref0 R → ∀ S : ℝ, (∀ k ∈ Ioc 0 K, ‖D M k‖ ≤ S) →
      L2d M.toMed (med0 hμ hμ1.le).toMed ≤
        Cs * S + ε K / K ^ 4 * Real.sqrt (diffData (med0 hμ hμ1.le) M).N4 := by
  rintro ⟨Cs, ε, hε, H⟩
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := hD
  have ev1 : ∀ᶠ K in atTop, |ε K| * (C + 1) < c1 / 2 := by
    have h := hε.abs.mul_const (C + 1)
    have h0 : |(0:ℝ)| * (C + 1) < c1 / 2 := by rw [abs_zero, zero_mul]; positivity
    exact (tendsto_order.1 h).2 _ h0
  have ev2 : ∀ᶠ K in atTop, |Cs| * (C + 1) < c1 / 2 * K := by
    filter_upwards [eventually_gt_atTop (|Cs| * (C + 1) / (c1 / 2))] with K hK
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < c1 / 2)).1 hK
    linarith
  obtain ⟨K, h1, h2, h3⟩ := (ev1.and (ev2.and (eventually_ge_atTop K0))).exists
  obtain ⟨M, hZ, hL, hN, hDb⟩ := hex K h3
  have hK1 : 1 ≤ K := hK0.trans h3
  have hH := H K hK1 M hZ (C / K ^ 5) hDb
  have hNC : Real.sqrt (diffData (med0 hμ hμ1.le) M).N4 ≤ C :=
    calc Real.sqrt (diffData (med0 hμ hμ1.le) M).N4 ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hN
      _ = C := Real.sqrt_sq hC
  exact no_o_arith hc1 hC hK1 hL (Real.sqrt_nonneg _) hNC rfl hH h1 h2

/-- **thm:bandlower** (`s = 4`, data difference): in
`‖q̃ - q‖₂ ≤ Cs sup_{(0,K]}|F(q̃) - F(q)| + C_β K^{-4} ‖q̃ - q‖_{H⁴}`
the factor `K^{-4}` cannot be replaced by `ε(K) K^{-4}` with `ε(K) → 0`. -/
theorem thm_bandlower_H4 {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedH4,
      M.InZH4 μ ref0 R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ S) →
      L2d M.toMed (med0 hμ hμ1.le).toMed ≤
        Cs * S + ε K / K ^ 4 * Real.sqrt (diffData (med0 hμ hμ1.le) M).N4 := by
  obtain ⟨b, hb, h0, hβ⟩ := exists_bump
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := bandlower_example_H4 hμ hμ1 hR hb h0 hβ
  refine no_o_gen hμ hμ1 (fun M k => Fdat M.q k - Fdat (fun _ => 0) k)
    ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, _, a5⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a5⟩

/-- **thm:bandlower** (`s = 4`, derivative `DF(0)h`, `h = q̃ - 0`). -/
theorem thm_bandlower_H4_DF {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedH4,
      M.InZH4 μ ref0 R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ S) →
      L2d M.toMed (med0 hμ hμ1.le).toMed ≤
        Cs * S + ε K / K ^ 4 * Real.sqrt (diffData (med0 hμ hμ1.le) M).N4 := by
  obtain ⟨b, hb, h0, hβ⟩ := exists_bump
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := bandlower_example_H4 hμ hμ1 hR hb h0 hβ
  refine no_o_gen hμ hμ1 (fun M k => DF (fun _ => 0) M.q k)
    ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, a4, _⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a4⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.bandlower_example_H4
#print axioms PaperVerify.IM2.thm_bandlower_H4
#print axioms PaperVerify.IM2.thm_bandlower_H4_DF
