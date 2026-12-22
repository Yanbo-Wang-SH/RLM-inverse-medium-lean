import PaperVerify.IM2RemLowerH4

/-! # thm:remlower, `s = 3 + σ`, `1/2 < σ < 1`

For every `λ > 2 - 1/s` there is no constant `C` with
`‖F(h) - F(0) - DF(0)h‖_{Y_K} ≤ C ‖h‖₂^λ` for all `h ∈ Z`, `K ≥ 1`.
Example: `h = c L^{-s} b(x)(1 + cos 2Lx)`, `K = L + 1`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

/-- lower bound for the `Y_{L+1}` norm of the remainder -/
theorem Ysq_rem_lower {N M : Med} {μ Q : ℝ} (hZ : N.InZ μ Q) (hZ' : M.InZ μ Q)
    (hN : ∀ x, N.q x = 0) {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B)
    (hB1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B) {a L β₁ τ d : ℝ} (hq : M.q = hfun b a L)
    (ha : 0 ≤ a) (hL : 2 ≤ L) (hβ : β₁ = ∫ x in (0:ℝ)..1, b x) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hdB : 48 * B ^ 2 * d ≤ β₁ ^ 2) (hLbig : 400 * B ^ 2 ≤ β₁ ^ 2 * L) (hτ1 : τ ≤ 1)
    (hτ : L ^ 3 * a ≤ τ)
    (hD : 32 * (Med.Ebar μ Q ^ 2 / μ) ^ 2 * B ^ 2 *
      (16 * (Med.Ebar μ Q ^ 2 / μ) ^ 2 * B ^ 2 + 4 * B) * τ ≤ β₁ ^ 2 / 32) :
    d * L ^ 2 * a ^ 4 * β₁ ^ 4 / 32768 ≤ Ysq (L + 1) (Rem N M) := by
  have hLp : 0 < L := by linarith
  have hpt : ∀ k ∈ Ioc (L - d) (L + d),
      1 / (2 * L) ^ 2 * (L ^ 2 * a ^ 2 * β₁ ^ 2 / 128) ^ 2 ≤ omg k * ‖Rem N M k‖ ^ 2 :=
    fun k hk => by
      have hkL : |k - L| ≤ d := abs_le.2 ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
      have hk0 : 0 < k := by linarith only [hk.1, hL, hd1]
      have hrem := rem_lower_pt hZ hZ' hN hb h0 hB hB1 hq ha hL (hkL.trans hd1) hβ
        ((mul_le_mul_of_nonneg_left hkL (by positivity : 0 ≤ 48 * B ^ 2)).trans hdB)
        hLbig hτ1 hτ hD (k := k)
      have hω := omg_ge hk0 (by linarith only [hk.2, hL, hd1] : k ≤ 2 * L) (by linarith)
      have hsq := pow_le_pow_left₀ (by positivity) hrem 2
      exact mul_le_mul hω hsq (sq_nonneg _) ((omg_bounds k).1)
  have hint := integrableOn_Rem hZ hZ' (L + 1) omg omg_meas omg_bounds
  have hlow := int_lower hint (fun k => mul_nonneg (omg_bounds k).1 (sq_nonneg _))
    (by linarith only [hL, hd1] : 0 ≤ L - d) (by linarith only [hd0]) (by linarith only [hd1]) hpt
  refine le_trans (le_of_eq ?_) hlow
  field_simp
  ring

lemma medS0_mem (σ : ℝ) {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    (medS0 σ hμ hμ1).InZHs μ (refS0 σ) R := by
  refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
  show Hsq σ (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0)
    (fun x => (0:ℝ) - 0) ≤ R ^ 2
  unfold Hsq
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, add_zero, zero_add]
  have : Sem σ (fun _ => (0:ℝ)) 0 1 = 0 := by simp [Sem]
  rw [this]; simp; positivity

/-- the example `h = a b (1 + cos 2Lx)`, `a = c/(L^σ L³)`, as an element of `Z` -/
theorem hfun_mem_Hs {σ μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B) {c G : ℝ}
    (hG : G = 4 * 65 ^ 2 + 2 * (257 ^ 2 / (2 - 2 * σ) + 130 ^ 2 / (2 * σ))) (hc : 0 < c)
    (hcB1 : 2 * (c * B) ≤ 1 - μ) (hcB2 : G * (c * B) ^ 2 ≤ R ^ 2) {L : ℝ} (hL2 : 2 ≤ L) :
    ∃ M : MedHs σ, M.InZHs μ (refS0 σ) R ∧ M.toMed.q = hfun b (c / (L ^ σ * L ^ 3)) L := by
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hbB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B := fun x hx => by
    have := hB 0 (by norm_num) x hx
    rwa [iteratedDeriv_zero] at this
  have hcB0 : 0 ≤ c * B := by positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = L ^ σ := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow hL1 hσ0.le
  have hu0 : 0 < u := by linarith
  rw [← hu]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / (u * L ^ 3) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haL3 : a * L ^ 3 = c / u := by rw [ha]; field_simp
  have hcu : c / u ≤ c := div_le_self hc.le hu1
  have hac : a ≤ c := by
    have : a ≤ a * L ^ 3 := le_mul_of_one_le_right ha0 (one_le_pow₀ hL1)
    linarith
  have hf := hfun_contDiff hb a L
  have hI3 : ∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j (hfun b a L) x| ≤ 65 * (c * B) / u :=
    fun j hj x hx => by
      refine (hfun_iter_le hb hB ha0 hL2 (hj.trans (by norm_num)) hx).trans ?_
      have e1 : (2:ℝ) ^ j ≤ 8 := by
        calc (2:ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
          _ = 8 := by norm_num
      have e2 : (2 * L) ^ j ≤ 8 * L ^ 3 := by
        calc (2 * L) ^ j ≤ (2 * L) ^ 3 := pow_le_pow_right₀ (by linarith) hj
          _ = 8 * L ^ 3 := by ring
      have e3 : 2 ^ j * (2 * L) ^ j ≤ 8 * (8 * L ^ 3) :=
        mul_le_mul e1 e2 (by positivity) (by norm_num)
      have e4 : (1:ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
      calc a * B * (1 + 2 ^ j * (2 * L) ^ j) ≤ a * B * (65 * L ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 65 * (a * L ^ 3 * B) := by ring
        _ = 65 * (c * B) / u := by rw [haL3]; ring
  have hI4 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 4 (hfun b a L) x| ≤ 257 * (c * B) * L / u :=
    fun x hx => by
      refine (hfun_iter_le hb hB ha0 hL2 le_rfl hx).trans ?_
      have e4 : (1:ℝ) ≤ L ^ 4 := one_le_pow₀ hL1
      calc a * B * (1 + 2 ^ 4 * (2 * L) ^ 4) ≤ a * B * (257 * L ^ 4) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 257 * (a * L ^ 3 * B) * L := by ring
        _ = 257 * (c * B) * L / u := by rw [haL3]; ring
  have hT : 65 * (c * B) / u ≤ 65 * (c * B) := div_le_self (by positivity) hu1
  have hI : ∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j (hfun b a L) x| ≤ 65 * (c * B) :=
    fun j hj x hx => (hI3 j hj x hx).trans hT
  have hoB : ∀ x, |hfun b a L x| ≤ 2 * a * B := fun x => by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · exact hfun_abs_le hbB ha0 (Ioo_subset_Icc_self hx)
    · rw [hfun_zero h0 a L x hx, abs_zero]; positivity
  have hlb : ∀ x, μ ≤ 1 + hfun b a L x := fun x => by
    have h1 := (abs_le.1 (hoB x)).1
    have h2 : a * B ≤ c * B := mul_le_mul_of_nonneg_right hac hB0
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M : MedHs σ,
      M = smoothMedS hσ0 hσ1 (hfun b a L) hf (hfun_zero h0 a L) hμ hlb := ⟨_, rfl⟩
  have i0 := int_sq_le_const hf.continuous (fun x hx => by
    have := hI 0 (by norm_num) x hx; rwa [iteratedDeriv_zero] at this)
  have i1 := int_sq_le_const (cont_iter hf 1 (by norm_num)) (hI 1 (by norm_num))
  have i2 := int_sq_le_const (cont_iter hf 2 (by norm_num)) (hI 2 (by norm_num))
  have i3 := int_sq_le_const (cont_iter hf 3 (by norm_num)) (hI 3 (by norm_num))
  have hsem := (sem3_le hf hσ0 hσ1 (ρ := 1 / L) (by positivity) (hI3 3 le_rfl) hI4).2
  rw [(rho_pows hLp).1, (rho_pows hLp).2, ← hu] at hsem
  have hsem' : (Sem σ (iteratedDeriv 3 (hfun b a L)) 0 1).toReal ≤
      2 * (257 ^ 2 / (2 - 2 * σ) + 130 ^ 2 / (2 * σ)) * (c * B) ^ 2 := by
    refine hsem.trans (le_of_eq ?_)
    have h1 : (2:ℝ) - 2 * σ ≠ 0 := by linarith
    field_simp
    ring
  have hZM : M.InZHs μ (refS0 σ) R := by
    refine ⟨hμ, fun x => by rw [hM]; exact hlb x, ?_⟩
    rw [hM]
    show Hsq σ (fun x => hfun b a L x - 0) (fun x => iteratedDeriv 1 (hfun b a L) x - 0)
      (fun x => iteratedDeriv 2 (hfun b a L) x - 0) (fun x => iteratedDeriv 3 (hfun b a L) x - 0)
      ≤ R ^ 2
    simp only [sub_zero]
    unfold Hsq
    refine le_trans ?_ hcB2
    rw [hG]; linarith
  exact ⟨M, hZM, by rw [hM]; rfl⟩

theorem thm_remlower_Hs {σ μ R lam : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) (hlam : 2 - 1 / (3 + σ) < lam) :
    ¬ ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K → ∀ M : MedHs σ, M.InZHs μ (refS0 σ) R →
      Yn K (Rem (medS0 σ hμ hμ1.le).toMed M.toMed) ≤
        C * L2d M.toMed (medS0 σ hμ hμ1.le).toMed ^ lam := by
  rintro ⟨Cc, H⟩
  have hσ0 : 0 < σ := by linarith
  obtain ⟨b, hb, h0, hβpos⟩ := exists_bump'
  obtain ⟨B, hB0, hB⟩ := exists_B hb
  obtain ⟨β₁, hβ⟩ : ∃ β₁ : ℝ, β₁ = ∫ x in (0:ℝ)..1, b x := ⟨_, rfl⟩
  rw [← hβ] at hβpos
  have hbB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B := fun x hx => by
    have := hB 0 (by norm_num) x hx
    rwa [iteratedDeriv_zero] at this
  have hd1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B := fun x hx => by
    have := hB 1 (by norm_num) x hx
    rwa [iteratedDeriv_one] at this
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4 * 65 ^ 2 + 2 * (257 ^ 2 / (2 - 2 * σ) + 130 ^ 2 / (2 * σ)) :=
    ⟨_, rfl⟩
  have hG0 : 0 < G := by
    have h1 : 0 < 2 - 2 * σ := by linarith
    rw [hG]; positivity
  have hsG : 0 < Real.sqrt G := Real.sqrt_pos.2 hG0
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 - μ) (R / Real.sqrt G) / (2 * (B + 1)) := ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / Real.sqrt G) := lt_min (by linarith) (by positivity)
  have hD0 : 0 < 2 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD0
  have hcD : c * (2 * (B + 1)) = min (1 - μ) (R / Real.sqrt G) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hcB0 : 0 ≤ c * B := by positivity
  have hcB1 : 2 * (c * B) ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / Real.sqrt G); nlinarith
  have hcB2 : G * (c * B) ^ 2 ≤ R ^ 2 := by
    have h1 : c * B ≤ R / Real.sqrt G := by
      have := min_le_right (1 - μ) (R / Real.sqrt G); nlinarith
    have h2 : (c * B) ^ 2 ≤ (R / Real.sqrt G) ^ 2 := pow_le_pow_left₀ hcB0 h1 2
    rw [div_pow, Real.sq_sqrt hG0.le, le_div_iff₀ hG0] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrS (refS0 σ) R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = Med.Ebar μ Q ^ 2 / μ := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 32 * Cr ^ 2 * B ^ 2 * (16 * Cr ^ 2 * B ^ 2 + 4 * B) := ⟨_, rfl⟩
  have hDn : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = min 1 (β₁ ^ 2 / (32 * (D + 1))) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτd]; exact lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := by rw [hτd]; exact min_le_left _ _
  have hDτ : D * τ ≤ β₁ ^ 2 / 32 := by
    have h1 : τ ≤ β₁ ^ 2 / (32 * (D + 1)) := by rw [hτd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = min 1 (β₁ ^ 2 / (48 * (B ^ 2 + 1))) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hdd]; exact lt_min one_pos (by positivity)
  have hd1' : d ≤ 1 := by rw [hdd]; exact min_le_left _ _
  have hdB : 48 * B ^ 2 * d ≤ β₁ ^ 2 := by
    have h1 : d ≤ β₁ ^ 2 / (48 * (B ^ 2 + 1)) := by rw [hdd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = Real.sqrt (d * β₁ ^ 4 * c ^ 4 / 32768) := ⟨_, rfl⟩
  have hs20 : 0 < s2 := by rw [hs2]; exact Real.sqrt_pos.2 (by positivity)
  have hlam' : 5 + 2 * σ < lam * (3 + σ) := by
    have h3 : 0 < 3 + σ := by linarith
    have e : 2 - 1 / (3 + σ) = (5 + 2 * σ) / (3 + σ) := by field_simp; ring
    rw [e, div_lt_iff₀ h3] at hlam
    exact hlam
  have hlam0 : 0 ≤ lam := by
    have : 0 < 1 / (3 + σ) := by positivity
    have : 1 / (3 + σ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  refine remlower_contra (p := 5 + 2 * σ) (e := 3 + σ) (lam := lam) (s2 := s2)
    (C0 := 2 * (c * B)) (Cc := Cc)
    (L0 := max 2 (max (400 * B ^ 2 / β₁ ^ 2) ((c / τ) ^ (1 / σ))))
    hs20 (by positivity) hlam0 hlam' ?_
  intro L hL0 _
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL0
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLbig : 400 * B ^ 2 ≤ β₁ ^ 2 * L := by
    have h1 : 400 * B ^ 2 / β₁ ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL0
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = L ^ σ := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow hL1 hσ0.le
  have hu0 : 0 < u := by linarith
  have hLτ : c ≤ τ * u := by
    have h1 : (c / τ) ^ (1 / σ) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL0
    have h2 : ((c / τ) ^ (1 / σ)) ^ σ ≤ L ^ σ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hσ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ0.ne', Real.rpow_one, ← hu,
      div_le_iff₀ hτ0] at h2
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / (u * L ^ 3) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haL3 : a * L ^ 3 = c / u := by rw [ha]; field_simp
  have hL3a : L ^ 3 * a ≤ τ := by
    rw [mul_comm, haL3, div_le_iff₀ hu0]; exact hLτ
  obtain ⟨M, hZM, hq⟩ := hfun_mem_Hs (R := R) hσ0 hσ1 hμ hb h0 hB0 hB hG hc hcB1 hcB2 hL2
  rw [← hu, ← ha] at hq
  have hZ0 : (medS0 σ hμ hμ1.le).InZHs μ (refS0 σ) R := medS0_mem σ hμ hμ1.le
  have hz0 : (medS0 σ hμ hμ1.le).InZ μ Q := by rw [hQ]; exact MedHs.InZHs.toInZ _ hσ hZ0
  have hzM : M.InZ μ Q := by rw [hQ]; exact MedHs.InZHs.toInZ _ hσ hZM
  have eu5 : L ^ (-(5 + 2 * σ)) = 1 / (u ^ 2 * L ^ 5) := by
    rw [Real.rpow_neg hLp.le, show 5 + 2 * σ = σ + σ + ((5:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add hLp, Real.rpow_add hLp, Real.rpow_natCast, ← hu, one_div]
    ring_nf
  have eu3 : L ^ (-(3 + σ)) = 1 / (u * L ^ 3) := by
    rw [Real.rpow_neg hLp.le, show 3 + σ = σ + ((3:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add hLp, Real.rpow_natCast, ← hu, one_div]
  refine ⟨Yn (L + 1) (Rem (medS0 σ hμ hμ1.le).toMed M.toMed),
    L2d M.toMed (medS0 σ hμ hμ1.le).toMed, ?_, Real.sqrt_nonneg _, ?_,
    H (L + 1) (by linarith only [hL2]) M hZM⟩
  · have hlow := Ysq_rem_lower hz0 hzM (fun _ => rfl) hb h0 hbB hd1 hq ha0 hL2 hβ hd0 hd1' hdB
      hLbig hτ1 hL3a (by rw [← hCr, ← hD]; exact hDτ)
    have hYs : (s2 * L ^ (-(5 + 2 * σ))) ^ 2 ≤
        Ysq (L + 1) (Rem (medS0 σ hμ hμ1.le).toMed M.toMed) := by
      refine le_trans (le_of_eq ?_) hlow
      rw [eu5, mul_pow, hs2, Real.sq_sqrt (by positivity), ha]
      field_simp
    unfold Yn
    exact (Real.le_sqrt' (by positivity)).2 hYs
  · show Real.sqrt (∫ x in (0:ℝ)..1, (M.toMed.q x - 0) ^ 2) ≤ _
    rw [hq]
    simp only [sub_zero]
    have hoB : ∀ x ∈ Icc (0:ℝ) 1, |hfun b a L x| ≤ 2 * a * B := fun x hx =>
      hfun_abs_le hbB ha0 hx
    have h1 := int_sq_le_const (hfun_contDiff hb a L).continuous hoB
    have h2 : Real.sqrt (∫ x in (0:ℝ)..1, hfun b a L x ^ 2) ≤ 2 * a * B := by
      calc _ ≤ Real.sqrt ((2 * a * B) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * a * B := Real.sqrt_sq (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [eu3, ha]; ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_remlower_Hs
