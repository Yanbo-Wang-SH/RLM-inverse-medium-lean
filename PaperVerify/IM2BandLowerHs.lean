import PaperVerify.IM2BandLower
import PaperVerify.IM2SemBound

/-! # thm:bandlower, `s = 3 + σ`, `1/2 < σ < 1`

Same example as for `s = 4`, with amplitude `a = c K^{-s} = c / (K^σ K³)`; the Slobodeckij
seminorm of `h_K'''` is bounded by `Sem_lip_fin` with `ρ = 1/K`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma sem_zero (σ : ℝ) : Sem σ (fun _ => (0:ℝ)) 0 1 ≠ ⊤ := by simp [Sem]

/-- the reference `q_ref = 0` -/
noncomputable def refS0 (σ : ℝ) : RefS σ where
  r0 := fun _ => 0
  r1 := fun _ => 0
  r2 := fun _ => 0
  r3 := fun _ => 0
  d0 := fun x _ => hasDerivAt_const x 0
  d1 := fun x _ => hasDerivAt_const x 0
  d2 := fun x _ => hasDerivAt_const x 0
  c0 := continuousOn_const
  c1 := continuousOn_const
  c2 := continuousOn_const
  c3 := continuous_const
  fin := sem_zero σ

/-- the zero medium -/
noncomputable def medS0 (σ : ℝ) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : MedHs σ where
  q := fun _ => 0
  q1 := fun _ => 0
  q2 := fun _ => 0
  q3 := fun _ => 0
  μ0 := μ
  hμ0 := hμ
  hd := fun x => hasDerivAt_const x 0
  hc1 := continuous_const
  h0 := fun _ _ => rfl
  hμ := fun x => by show μ ≤ 1 + 0; linarith
  hd2 := fun x _ => hasDerivAt_const x 0
  hd3 := fun x _ => hasDerivAt_const x 0
  hc2 := continuousOn_const
  hc3 := continuousOn_const
  hm2 := measurable_const
  c3 := continuous_const
  fin := sem_zero σ

lemma sem3_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {σ S3 S4 ρ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hρ : 0 < ρ) (h3 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 3 f x| ≤ S3)
    (h4 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 4 f x| ≤ S4) :
    Sem σ (iteratedDeriv 3 f) 0 1 ≠ ⊤ ∧ (Sem σ (iteratedDeriv 3 f) 0 1).toReal ≤
      2 * (S4 ^ 2 * (ρ ^ (2 - 2 * σ) / (2 - 2 * σ)) +
        (2 * S3) ^ 2 * (ρ ^ (-(2 * σ)) / (2 * σ))) := by
  refine Sem_lip_fin hσ0 hσ1 hρ (fun x hx y hy => ?_) (fun x hx y hy => ?_)
  · have a := h3 x (Ioc_subset_Icc_self hx)
    have b := h3 y (Ioc_subset_Icc_self hy)
    have := abs_sub (iteratedDeriv 3 f x) (iteratedDeriv 3 f y)
    linarith
  · have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv 3 f)
      (C := S4) (fun z _ => (hf.differentiable_iteratedDeriv 3
        (mod_cast (by norm_num : (3:ℕ) < 4))) z)
      (fun z hz => by rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact h4 z hz)
      (Ioc_subset_Icc_self hy) (Ioc_subset_Icc_self hx)
    simpa [Real.norm_eq_abs] using this

lemma sem3_fin {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Sem σ (iteratedDeriv 3 f) 0 1 ≠ ⊤ := by
  obtain ⟨B, -, hB⟩ := exists_B hf
  exact (sem3_le hf hσ0 hσ1 one_pos (hB 3 (by norm_num)) (hB 4 (by norm_num))).1

/-- a `C⁴` function vanishing outside `(0,1)` as a medium of the `H^{3+σ}` class -/
noncomputable def smoothMedS {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 4 f) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) {μ : ℝ} (hμ : 0 < μ)
    (lb : ∀ x, μ ≤ 1 + f x) : MedHs σ where
  q := f
  q1 := iteratedDeriv 1 f
  q2 := iteratedDeriv 2 f
  q3 := iteratedDeriv 3 f
  μ0 := μ
  hμ0 := hμ
  hd := fun x => by
    have := hasDerivAt_iter hf 0 (by norm_num) x
    rwa [iteratedDeriv_zero] at this
  hc1 := cont_iter hf 1 (by norm_num)
  h0 := h0
  hμ := lb
  hd2 := fun x _ => hasDerivAt_iter hf 1 (by norm_num) x
  hd3 := fun x _ => hasDerivAt_iter hf 2 (by norm_num) x
  hc2 := (cont_iter hf 2 (by norm_num)).continuousOn
  hc3 := (cont_iter hf 3 (by norm_num)).continuousOn
  hm2 := (cont_iter hf 2 (by norm_num)).measurable
  c3 := cont_iter hf 3 (by norm_num)
  fin := sem3_fin hf hσ0 hσ1

lemma osc_iter_le' {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) {B a K : ℝ}
    (hB : ∀ i ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B)
    (ha : 0 ≤ a) (hK : 1 ≤ K) {j : ℕ} (hj : j ≤ 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (osc b a K) x| ≤ a * (2 ^ j * B * (4 * K) ^ j) := by
  have e : iteratedDeriv j (osc b a K) x =
      a * iteratedDeriv j (fun y => b y * Real.cos (4 * K * y)) x :=
    iteratedDeriv_const_mul_field a (fun y => b y * Real.cos (4 * K * y))
  rw [e, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (iter_prod_le hb (lam := 4 * K) (by linarith) (fun i hi => hB i hi x hx) hj) ha

lemma rho_pows {K σ : ℝ} (hK : 0 < K) :
    (1 / K) ^ (2 - 2 * σ) = (K ^ σ) ^ 2 / K ^ 2 ∧ (1 / K) ^ (-(2 * σ)) = (K ^ σ) ^ 2 := by
  constructor
  · rw [one_div, Real.inv_rpow hK.le, ← Real.rpow_neg hK.le,
      show -(2 - 2 * σ) = σ + σ + (-2) by ring, Real.rpow_add hK, Real.rpow_add hK,
      Real.rpow_neg hK.le, Real.rpow_two]
    ring
  · rw [one_div, Real.inv_rpow hK.le, Real.rpow_neg hK.le, inv_inv,
      show 2 * σ = σ + σ by ring, Real.rpow_add hK]
    ring

lemma no_o_arith2 {c1 C Cs u P e N S L : ℝ} (hC : 0 ≤ C) (hu : 0 < u) (hP : 0 < P)
    (hL : c1 / P ≤ L) (hN0 : 0 ≤ N) (hN : N ≤ C) (hS : S = C / (u * P))
    (H : L ≤ Cs * S + e / P * N) (he : |e| * (C + 1) < c1 / 2)
    (hCs : |Cs| * (C + 1) < c1 / 2 * u) : False := by
  rw [hS] at H
  have h := mul_le_mul_of_nonneg_right (hL.trans H) (mul_pos hu hP).le
  have e1 : c1 / P * (u * P) = c1 * u := by field_simp
  have e2 : (Cs * (C / (u * P)) + e / P * N) * (u * P) = Cs * C + e * N * u := by field_simp
  rw [e1, e2] at h
  have t1 : e * N ≤ |e| * (C + 1) := by
    nlinarith [le_abs_self e, abs_nonneg e, mul_nonneg (abs_nonneg e) hN0,
      mul_le_mul_of_nonneg_left hN (abs_nonneg e),
      mul_le_mul_of_nonneg_right (le_abs_self e) hN0]
  have t2 : Cs * C ≤ |Cs| * (C + 1) := by
    nlinarith [le_abs_self Cs, abs_nonneg Cs, mul_le_mul_of_nonneg_right (le_abs_self Cs) hC]
  have t3 := mul_le_mul_of_nonneg_right t1 hu.le
  have t4 := mul_lt_mul_of_pos_right he hu
  nlinarith

/-- **thm:bandlower** (`s = 3 + σ`), the example. -/
theorem bandlower_example_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) {b : ℝ → ℝ}
    (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)
    (hβ : 0 < ∫ x in (0:ℝ)..1, b x ^ 2) :
    ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : MedHs σ,
      M.InZHs μ (refS0 σ) R ∧
      c1 / (K ^ σ * K ^ 3) ≤ L2d M.toMed (medS0 σ hμ hμ1.le).toMed ∧
      diffN (medS0 σ hμ hμ1.le) M ≤ C ^ 2 ∧
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ C / (K ^ σ * (K ^ σ * K ^ 3))) ∧
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ C / (K ^ σ * (K ^ σ * K ^ 3))) := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨B, hB0, hB⟩ := exists_B hb
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ∫ x in (0:ℝ)..1, b x ^ 2 := ⟨_, rfl⟩
  rw [← hβdef] at hβ
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4 * 512 ^ 2 + 2 * (4096 ^ 2 / (2 - 2 * σ) + 1024 ^ 2 / (2 * σ)) :=
    ⟨_, rfl⟩
  have hG0 : 0 < G := by
    have h1 : 0 < 2 - 2 * σ := by linarith
    rw [hG]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 - μ) (R / Real.sqrt G) / (B + 1) := ⟨_, rfl⟩
  have hsG : 0 < Real.sqrt G := Real.sqrt_pos.2 hG0
  have hm : 0 < min (1 - μ) (R / Real.sqrt G) := lt_min (by linarith) (by positivity)
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm (by linarith)
  have hcD : c * (B + 1) = min (1 - μ) (R / Real.sqrt G) := by
    rw [hcdef]; exact div_mul_cancel₀ _ (by linarith : B + 1 ≠ 0)
  have hcB0 : 0 ≤ c * B := by positivity
  have hcB1 : c * B ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / Real.sqrt G); nlinarith
  have hcB2 : G * (c * B) ^ 2 ≤ R ^ 2 := by
    have h1 : c * B ≤ R / Real.sqrt G := by
      have := min_le_right (1 - μ) (R / Real.sqrt G); nlinarith
    have h2 : (c * B) ^ 2 ≤ (R / Real.sqrt G) ^ 2 := pow_le_pow_left₀ hcB0 h1 2
    rw [div_pow, Real.sq_sqrt hG0.le, le_div_iff₀ hG0] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrS (refS0 σ) R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (Med.Ebar μ Q ^ 2 / μ) ^ 3 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  refine ⟨c * Real.sqrt β / 2, Real.sqrt G * (c * B) + Cr * (c * B) ^ 2 + c * B,
    max 1 (B ^ 2 / (2 * β)), by positivity, by positivity, le_max_left _ _, ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hKβ : B ^ 2 / (4 * K) ≤ β / 2 := by
    have h1 : B ^ 2 / (2 * β) ≤ K := (le_max_right _ _).trans hK
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = K ^ σ := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow hK1 hσ0.le
  have hu0 : 0 < u := by linarith
  have huK : u ≤ K := by
    rw [hu]
    have := Real.rpow_le_rpow_of_exponent_le hK1 hσ1.le
    rwa [Real.rpow_one] at this
  rw [← hu]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / (u * K ^ 3) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ c := by
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hK1 (n := 3), mul_le_mul hu1 (one_le_pow₀ hK1 (n := 3)) zero_le_one hu0.le]
  have haK3 : a * K ^ 3 = c / u := by rw [ha]; field_simp
  have hcu : c / u ≤ c := div_le_self hc.le hu1
  -- pointwise bounds
  have hI3 : ∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j (osc b a K) x| ≤ 512 * (c * B) / u :=
    fun j hj x hx => by
      refine (osc_iter_le' hb hB ha0 hK1 (hj.trans (by norm_num)) hx).trans ?_
      have e1 : (2:ℝ) ^ j ≤ 8 := by
        calc (2:ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
          _ = 8 := by norm_num
      have e2 : (4 * K) ^ j ≤ 64 * K ^ 3 := by
        calc (4 * K) ^ j ≤ (4 * K) ^ 3 := pow_le_pow_right₀ (by linarith) hj
          _ = 64 * K ^ 3 := by ring
      have e3 : 2 ^ j * B * (4 * K) ^ j ≤ 8 * B * (64 * K ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right e1 hB0) e2 (by positivity) (by positivity)
      calc a * (2 ^ j * B * (4 * K) ^ j) ≤ a * (8 * B * (64 * K ^ 3)) :=
            mul_le_mul_of_nonneg_left e3 ha0
        _ = 512 * (a * K ^ 3) * B := by ring
        _ = 512 * (c * B) / u := by rw [haK3]; ring
  have hI4 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 4 (osc b a K) x| ≤ 4096 * (c * B) * K / u :=
    fun x hx => by
      refine (osc_iter_le' hb hB ha0 hK1 le_rfl hx).trans (le_of_eq ?_)
      calc a * (2 ^ 4 * B * (4 * K) ^ 4) = 4096 * (a * K ^ 3) * B * K := by ring
        _ = 4096 * (c * B) * K / u := by rw [haK3]; ring
  have hT : 512 * (c * B) / u ≤ 512 * (c * B) := div_le_self (by positivity) hu1
  have hI : ∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j (osc b a K) x| ≤ 512 * (c * B) :=
    fun j hj x hx => (hI3 j hj x hx).trans hT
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
  obtain ⟨M, hM⟩ : ∃ M : MedHs σ,
      M = smoothMedS hσ0 hσ1 (osc b a K) hf (osc_zero h0 a K) hμ hlb := ⟨_, rfl⟩
  have i0 := int_sq_le_const hf.continuous (fun x hx => by
    have := hI 0 (by norm_num) x hx; rwa [iteratedDeriv_zero] at this)
  have i1 := int_sq_le_const (cont_iter hf 1 (by norm_num)) (hI 1 (by norm_num))
  have i2 := int_sq_le_const (cont_iter hf 2 (by norm_num)) (hI 2 (by norm_num))
  have i3 := int_sq_le_const (cont_iter hf 3 (by norm_num)) (hI 3 (by norm_num))
  have hsem := (sem3_le hf hσ0 hσ1 (ρ := 1 / K) (by positivity) (hI3 3 le_rfl) hI4).2
  rw [(rho_pows hK0).1, (rho_pows hK0).2, ← hu] at hsem
  have hsem' : (Sem σ (iteratedDeriv 3 (osc b a K)) 0 1).toReal ≤
      2 * (4096 ^ 2 / (2 - 2 * σ) + 1024 ^ 2 / (2 * σ)) * (c * B) ^ 2 := by
    refine hsem.trans (le_of_eq ?_)
    have h1 : (2:ℝ) - 2 * σ ≠ 0 := by linarith
    field_simp
    ring
  have hsum : (∫ x in (0:ℝ)..1, osc b a K x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 1 (osc b a K) x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 2 (osc b a K) x ^ 2) +
      (∫ x in (0:ℝ)..1, iteratedDeriv 3 (osc b a K) x ^ 2) +
      (Sem σ (iteratedDeriv 3 (osc b a K)) 0 1).toReal ≤ G * (c * B) ^ 2 := by
    rw [hG]; nlinarith
  have hZM : M.InZHs μ (refS0 σ) R := by
    refine ⟨hμ, fun x => by rw [hM]; exact hlb x, ?_⟩
    rw [hM]
    show Hsq σ (fun x => osc b a K x - 0) (fun x => iteratedDeriv 1 (osc b a K) x - 0)
      (fun x => iteratedDeriv 2 (osc b a K) x - 0) (fun x => iteratedDeriv 3 (osc b a K) x - 0)
      ≤ R ^ 2
    simp only [sub_zero]
    unfold Hsq
    exact hsum.trans hcB2
  have hZ0 : (medS0 σ hμ hμ1.le).InZHs μ (refS0 σ) R := by
    refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
    show Hsq σ (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0)
      (fun x => (0:ℝ) - 0) ≤ R ^ 2
    unfold Hsq
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, add_zero, zero_add]
    have : Sem σ (fun _ => (0:ℝ)) 0 1 = 0 := by simp [Sem]
    rw [this]; simp; positivity
  have hDF : ∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) (osc b a K) k‖ ≤ c * B / (u * (u * K ^ 3)) :=
    fun k hk => by
      have := DF_osc_le hb h0 (hB 2 (by norm_num)) ha0 hK1 hk.1 hk.2
      refine this.trans ?_
      rw [ha, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : c * B * (u * (u * K ^ 3)) ≤ c * B * (u * K ^ 3 * (4 * K)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcB0
        have := mul_le_mul_of_nonneg_right (show u ≤ 4 * K by linarith)
          (mul_pos hu0 (pow_pos hK0 3)).le
        linarith
      linarith
  refine ⟨M, hZM, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    show c * Real.sqrt β / 2 / (u * K ^ 3) ≤
      Real.sqrt (∫ x in (0:ℝ)..1, (osc b a K x - 0) ^ 2)
    simp only [sub_zero]
    have hd1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B := fun x hx => by
      have := hB 1 (by norm_num) x hx
      rwa [iteratedDeriv_one] at this
    have h := L2_osc_ge hb h0 hbB hd1 a (lam := 4 * K) (by positivity)
    rw [← hβdef] at h
    have h' : a ^ 2 / 2 * (β / 2) ≤ ∫ x in (0:ℝ)..1, osc b a K x ^ 2 := by
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : c * Real.sqrt β / 2 / (u * K ^ 3) = Real.sqrt (a ^ 2 / 2 * (β / 2)) := by
      rw [show a ^ 2 / 2 * (β / 2) = (a / 2) ^ 2 * β by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), ha]
      ring
    rw [e]
    exact Real.sqrt_le_sqrt h'
  · rw [hM]
    show Hsq σ (fun x => osc b a K x - 0) (fun x => iteratedDeriv 1 (osc b a K) x - 0)
      (fun x => iteratedDeriv 2 (osc b a K) x - 0) (fun x => iteratedDeriv 3 (osc b a K) x - 0)
      ≤ _
    simp only [sub_zero]
    unfold Hsq
    refine hsum.trans ?_
    have hpos : 0 ≤ Cr * (c * B) ^ 2 + c * B := by positivity
    have e : G * (c * B) ^ 2 = (Real.sqrt G * (c * B)) ^ 2 := by
      rw [mul_pow (Real.sqrt G), Real.sq_sqrt hG0.le]
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · intro k hk
    rw [hM]
    show ‖DF (fun _ => 0) (osc b a K) k‖ ≤ _
    refine (hDF k hk).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ Cr * (c * B) ^ 2 := by positivity
    have : 0 ≤ Real.sqrt G * (c * B) := by positivity
    linarith
  · intro k hk
    have hz0 : (medS0 σ hμ hμ1.le).InZ μ Q := by rw [hQ]; exact MedHs.InZHs.toInZ _ hσ hZ0
    have hzM : M.InZ μ Q := by rw [hQ]; exact MedHs.InZHs.toInZ _ hσ hZM
    have hrem := Rem_le_cubic hz0 hzM (k := k) hk.1.ne'
    rw [← hCr] at hrem
    have hhd : hd (medS0 σ hμ hμ1.le).toMed M.toMed = osc b a K := by
      funext x; rw [hM]; show osc b a K x - 0 = osc b a K x; ring
    have hL1 : ∫ t in (0:ℝ)..1, |hd (medS0 σ hμ hμ1.le).toMed M.toMed t| ≤ a * B := by
      rw [hhd]
      have := intervalIntegral.integral_mono_on zero_le_one (f := fun x => |osc b a K x|)
        (g := fun _ => a * B) (hf.continuous.abs.intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume)) (fun x _ => hoB x)
      simpa using this
    have hL0 : 0 ≤ ∫ t in (0:ℝ)..1, |hd (medS0 σ hμ hμ1.le).toMed M.toMed t| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have hk3 : |k| ^ 3 ≤ K ^ 3 := by
      rw [abs_of_pos hk.1]; exact pow_le_pow_left₀ hk.1.le hk.2 3
    have hrem2 : ‖Rem (medS0 σ hμ hμ1.le).toMed M.toMed k‖ ≤ K ^ 3 * Cr * (a * B) ^ 2 := by
      refine hrem.trans ?_
      have hsq : (∫ t in (0:ℝ)..1, |hd (medS0 σ hμ hμ1.le).toMed M.toMed t|) ^ 2 ≤
          (a * B) ^ 2 := pow_le_pow_left₀ hL0 hL1 2
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk3 hCr0) hsq (sq_nonneg _) (by positivity)
    have hsplit : Fdat M.q k - Fdat (fun _ => 0) k =
        Rem (medS0 σ hμ hμ1.le).toMed M.toMed k + DF (fun _ => 0) (osc b a K) k := by
      rw [← hhd]
      show _ = Fdat M.q k - Fdat (fun _ => 0) k -
        DF (fun _ => 0) (hd (medS0 σ hμ hμ1.le).toMed M.toMed) k +
        DF (fun _ => 0) (hd (medS0 σ hμ hμ1.le).toMed M.toMed) k
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have e3 : K ^ 3 * Cr * (a * B) ^ 2 ≤ Cr * (c * B) ^ 2 / (u * (u * K ^ 3)) := by
      rw [ha, le_div_iff₀ (by positivity)]
      have : K ^ 3 * Cr * (c / (u * K ^ 3) * B) ^ 2 * (u * (u * K ^ 3)) = Cr * (c * B) ^ 2 := by
        field_simp
      rw [this]
    have e4 : Cr * (c * B) ^ 2 / (u * (u * K ^ 3)) + c * B / (u * (u * K ^ 3)) ≤
        (Real.sqrt G * (c * B) + Cr * (c * B) ^ 2 + c * B) / (u * (u * K ^ 3)) := by
      rw [← add_div]
      have : 0 ≤ Real.sqrt G * (c * B) := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (add_le_add (hrem2.trans e3) (hDF k hk)).trans e4

lemma no_o_gen_Hs {σ μ R : ℝ} (hσ0 : 0 < σ) (hμ : 0 < μ) (hμ1 : μ < 1) (D : MedHs σ → ℝ → ℂ)
    (hD : ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : MedHs σ,
      M.InZHs μ (refS0 σ) R ∧
      c1 / (K ^ σ * K ^ 3) ≤ L2d M.toMed (medS0 σ hμ hμ1.le).toMed ∧
      diffN (medS0 σ hμ hμ1.le) M ≤ C ^ 2 ∧
      ∀ k ∈ Ioc 0 K, ‖D M k‖ ≤ C / (K ^ σ * (K ^ σ * K ^ 3))) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedHs σ,
      M.InZHs μ (refS0 σ) R → ∀ S : ℝ, (∀ k ∈ Ioc 0 K, ‖D M k‖ ≤ S) →
      L2d M.toMed (medS0 σ hμ hμ1.le).toMed ≤
        Cs * S + ε K * K ^ (-(3 + σ)) * Real.sqrt (diffN (medS0 σ hμ hμ1.le) M) := by
  rintro ⟨Cs, ε, hε, H⟩
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := hD
  have ev1 : ∀ᶠ K in atTop, |ε K| * (C + 1) < c1 / 2 := by
    have h := hε.abs.mul_const (C + 1)
    have h0 : |(0:ℝ)| * (C + 1) < c1 / 2 := by rw [abs_zero, zero_mul]; positivity
    exact (tendsto_order.1 h).2 _ h0
  have ev2 : ∀ᶠ K : ℝ in atTop, |Cs| * (C + 1) < c1 / 2 * K ^ σ := by
    filter_upwards [(tendsto_rpow_atTop hσ0).eventually_gt_atTop (|Cs| * (C + 1) / (c1 / 2))]
      with K hK
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < c1 / 2)).1 hK
    linarith
  obtain ⟨K, h1, h2, h3⟩ := (ev1.and (ev2.and (eventually_ge_atTop K0))).exists
  obtain ⟨M, hZ, hL, hN, hDb⟩ := hex K h3
  have hK1 : 1 ≤ K := hK0.trans h3
  have hK0' : 0 < K := by linarith
  have hH := H K hK1 M hZ _ hDb
  have eK : K ^ (-(3 + σ)) = 1 / (K ^ σ * K ^ 3) := by
    rw [Real.rpow_neg hK0'.le, show (3:ℝ) + σ = σ + ((3:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add hK0', Real.rpow_natCast, one_div]
  rw [eK, mul_one_div] at hH
  have hNC : Real.sqrt (diffN (medS0 σ hμ hμ1.le) M) ≤ C :=
    calc Real.sqrt (diffN (medS0 σ hμ hμ1.le) M) ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hN
      _ = C := Real.sqrt_sq hC
  exact no_o_arith2 hC (Real.rpow_pos_of_pos hK0' σ)
    (mul_pos (Real.rpow_pos_of_pos hK0' σ) (pow_pos hK0' 3)) hL (Real.sqrt_nonneg _) hNC rfl hH
    h1 h2

/-- **thm:bandlower** (`s = 3 + σ`, data difference): the factor `K^{-s}` of thm:sharp cannot
be replaced by `ε(K) K^{-s}` with `ε(K) → 0`, even with the sup norm of the data on `(0,K]`. -/
theorem thm_bandlower_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedHs σ,
      M.InZHs μ (refS0 σ) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ S) →
      L2d M.toMed (medS0 σ hμ hμ1.le).toMed ≤
        Cs * S + ε K * K ^ (-(3 + σ)) * Real.sqrt (diffN (medS0 σ hμ hμ1.le) M) := by
  obtain ⟨b, hb, h0, hβ⟩ := exists_bump
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := bandlower_example_Hs hσ hσ1 hμ hμ1 hR hb h0 hβ
  refine no_o_gen_Hs (by linarith) hμ hμ1 (fun M k => Fdat M.q k - Fdat (fun _ => 0) k)
    ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, _, a5⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a5⟩

/-- **thm:bandlower** (`s = 3 + σ`, derivative `DF(0)h`). -/
theorem thm_bandlower_Hs_DF {σ μ R : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedHs σ,
      M.InZHs μ (refS0 σ) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ S) →
      L2d M.toMed (medS0 σ hμ hμ1.le).toMed ≤
        Cs * S + ε K * K ^ (-(3 + σ)) * Real.sqrt (diffN (medS0 σ hμ hμ1.le) M) := by
  obtain ⟨b, hb, h0, hβ⟩ := exists_bump
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := bandlower_example_Hs hσ hσ1 hμ hμ1 hR hb h0 hβ
  refine no_o_gen_Hs (by linarith) hμ hμ1 (fun M k => DF (fun _ => 0) M.q k)
    ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, a4, _⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a4⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.bandlower_example_Hs
#print axioms PaperVerify.IM2.thm_bandlower_Hs
#print axioms PaperVerify.IM2.thm_bandlower_Hs_DF
