import PaperVerify.IM2RemLow4

/-! # thm:remlower, `s = 4`

For every `λ > 2 - 1/s = 7/4` there is no constant `C` with
`‖F(h) - F(0) - DF(0)h‖_{Y_K} ≤ C ‖h‖₂^λ` for all `h ∈ Z`, `K ≥ 1`.
Example: `h = c L^{-4} b(x)(1 + cos 2Lx)`, `K = L + 1`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma rpow_neg_nat {L : ℝ} (hL : 0 < L) (n : ℕ) : L ^ (-(n : ℝ)) = 1 / L ^ n := by
  rw [Real.rpow_neg hL.le, Real.rpow_natCast, one_div]

lemma omg_ge {k L : ℝ} (hk : 0 < k) (hkL : k ≤ 2 * L) (hL1 : 1 ≤ L) :
    1 / (2 * L) ^ 2 ≤ omg k := by
  have hL : 0 < L := by linarith
  unfold omg
  refine le_min ?_ ?_
  · rw [div_le_one (by positivity)]; nlinarith
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hk.le hkL 2)

theorem thm_remlower_H4 {μ R lam : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hR : 0 < R)
    (hlam : 7 / 4 < lam) :
    ¬ ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K → ∀ M : MedH4, M.InZH4 μ ref0 R →
      Yn K (Rem (med0 hμ hμ1.le).toMed M.toMed) ≤
        C * L2d M.toMed (med0 hμ hμ1.le).toMed ^ lam := by
  rintro ⟨Cc, H⟩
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
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 - μ) (R / 3) / (514 * (B + 1)) := ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / 3) := lt_min (by linarith) (by positivity)
  have hD0 : 0 < 514 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD0
  have hcD : c * (514 * (B + 1)) = min (1 - μ) (R / 3) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hcB0 : 0 ≤ c * B := by positivity
  have hcB1 : 2 * (c * B) ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / 3); nlinarith
  have hcB2 : 257 * (c * B) ≤ R / 6 := by
    have := min_le_right (1 - μ) (R / 3); nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Qr ref0 R := ⟨_, rfl⟩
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
  refine remlower_contra (p := ((7:ℕ):ℝ)) (e := ((4:ℕ):ℝ)) (lam := lam) (s2 := s2)
    (C0 := 2 * (c * B)) (Cc := Cc) (L0 := max 2 (max (400 * B ^ 2 / β₁ ^ 2) (c / τ)))
    hs20 (by positivity) (by linarith) (by push_cast; linarith) ?_
  intro L hL0 _
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL0
  have hLp : 0 < L := by linarith
  have hLbig : 400 * B ^ 2 ≤ β₁ ^ 2 * L := by
    have h1 : 400 * B ^ 2 / β₁ ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL0
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hLτ : c ≤ τ * L := by
    have h1 : c / τ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL0
    rwa [div_le_iff₀ hτ0, mul_comm] at h1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / L ^ 4 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haL4 : a * L ^ 4 = c := by rw [ha]; field_simp
  have hac : a ≤ c := by
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ L) (n := 4)]
  have hL3a : L ^ 3 * a ≤ τ := by
    have : L ^ 3 * a = c / L := by rw [ha]; field_simp
    rw [this, div_le_iff₀ hLp]; exact hLτ
  have hf := hfun_contDiff hb a L
  have hI : ∀ j ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j (hfun b a L) x| ≤ 257 * (c * B) :=
    fun j hj x hx => by
      refine (hfun_iter_le hb hB ha0 hL2 hj hx).trans ?_
      have e1 : (2:ℝ) ^ j ≤ 16 := by
        calc (2:ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
          _ = 16 := by norm_num
      have e2 : (2 * L) ^ j ≤ 16 * L ^ 4 := by
        calc (2 * L) ^ j ≤ (2 * L) ^ 4 := pow_le_pow_right₀ (by linarith) hj
          _ = 16 * L ^ 4 := by ring
      have e3 : 2 ^ j * (2 * L) ^ j ≤ 16 * (16 * L ^ 4) :=
        mul_le_mul e1 e2 (by positivity) (by norm_num)
      have e4 : (1:ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
      calc a * B * (1 + 2 ^ j * (2 * L) ^ j) ≤ a * B * (257 * L ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 257 * (a * L ^ 4 * B) := by ring
        _ = 257 * (c * B) := by rw [haL4]
  have hoB : ∀ x, |hfun b a L x| ≤ 2 * a * B := fun x => by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · exact hfun_abs_le hbB ha0 (Ioo_subset_Icc_self hx)
    · rw [hfun_zero h0 a L x hx, abs_zero]; positivity
  have hlb : ∀ x, μ ≤ 1 + hfun b a L x := fun x => by
    have h1 := (abs_le.1 (hoB x)).1
    have h2 : a * B ≤ c * B := mul_le_mul_of_nonneg_right hac hB0
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M : MedH4, M = smoothMed (hfun b a L) hf (hfun_zero h0 a L) hμ hlb :=
    ⟨_, rfl⟩
  have i0 := int_sq_le_const hf.continuous (fun x hx => by
    have := hI 0 (by norm_num) x hx; rwa [iteratedDeriv_zero] at this)
  have i1 := int_sq_le_const (cont_iter hf 1 (by norm_num)) (hI 1 (by norm_num))
  have i2 := int_sq_le_const (cont_iter hf 2 (by norm_num)) (hI 2 (by norm_num))
  have i3 := int_sq_le_const (cont_iter hf 3 (by norm_num)) (hI 3 (by norm_num))
  have i4 := int_sq_le_const (cont_iter hf 4 (by norm_num)) (hI 4 (by norm_num))
  have hZM : M.InZH4 μ ref0 R := by
    refine ⟨hμ, fun x => by rw [hM]; exact hlb x, ?_⟩
    rw [hM]
    show H4sq (fun x => hfun b a L x - 0) (fun x => iteratedDeriv 1 (hfun b a L) x - 0)
      (fun x => iteratedDeriv 2 (hfun b a L) x - 0) (fun x => iteratedDeriv 3 (hfun b a L) x - 0)
      (fun x => iteratedDeriv 4 (hfun b a L) x - 0) ≤ R ^ 2
    simp only [sub_zero]
    unfold H4sq
    have : (257 * (c * B)) ^ 2 ≤ (R / 6) ^ 2 := pow_le_pow_left₀ (by positivity) hcB2 2
    nlinarith
  have hZ0 : (med0 hμ hμ1.le).InZH4 μ ref0 R := by
    refine ⟨hμ, fun x => by show μ ≤ 1 + 0; linarith, ?_⟩
    show H4sq (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0)
      (fun x => (0:ℝ) - 0) (fun x => (0:ℝ) - 0) ≤ R ^ 2
    unfold H4sq
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, add_zero]
    positivity
  have hz0 : (med0 hμ hμ1.le).InZ μ Q := by rw [hQ]; exact MedH4.InZH4.toInZ _ hZ0
  have hzM : M.InZ μ Q := by rw [hQ]; exact MedH4.InZH4.toInZ _ hZM
  have hq : M.toMed.q = hfun b a L := by rw [hM]; rfl
  refine ⟨Yn (L + 1) (Rem (med0 hμ hμ1.le).toMed M.toMed),
    L2d M.toMed (med0 hμ hμ1.le).toMed, ?_, Real.sqrt_nonneg _, ?_,
    H (L + 1) (by linarith) M hZM⟩
  · -- lower bound for the Y norm
    have hpt : ∀ k ∈ Ioc (L - d) (L + d),
        1 / (2 * L) ^ 2 * (L ^ 2 * a ^ 2 * β₁ ^ 2 / 128) ^ 2 ≤
          omg k * ‖Rem (med0 hμ hμ1.le).toMed M.toMed k‖ ^ 2 := fun k hk => by
      have hkL : |k - L| ≤ d := by rw [abs_le]; constructor <;> linarith [hk.1, hk.2]
      have hk0 : 0 < k := by linarith [hk.1]
      have hrem := rem_lower_pt hz0 hzM (fun _ => rfl) hb h0 hbB hd1 hq ha0 hL2
        (hkL.trans hd1') hβ
        (by nlinarith [mul_le_mul_of_nonneg_left hkL (by positivity : 0 ≤ 48 * B ^ 2)])
        hLbig hτ1 hL3a (by rw [← hCr, ← hD]; exact hDτ) (k := k)
      have hω := omg_ge hk0 (by linarith [hk.2] : k ≤ 2 * L) (by linarith)
      have hsq := pow_le_pow_left₀ (by positivity) hrem 2
      exact mul_le_mul hω hsq (by positivity) ((omg_bounds k).1)
    have hint := integrableOn_Rem hz0 hzM (L + 1) omg omg_meas omg_bounds
    have hlow := int_lower hint (fun k => mul_nonneg (omg_bounds k).1 (sq_nonneg _))
      (by linarith : 0 ≤ L - d) (by linarith) (by linarith) hpt
    have hYs : (s2 * L ^ (-((7:ℕ):ℝ))) ^ 2 ≤ Ysq (L + 1) (Rem (med0 hμ hμ1.le).toMed M.toMed) := by
      refine le_trans (le_of_eq ?_) hlow
      rw [rpow_neg_nat hLp, mul_pow, hs2, Real.sq_sqrt (by positivity), ha]
      field_simp
      ring
    unfold Yn
    exact (Real.le_sqrt' (by positivity)).2 hYs
  · -- upper bound for the L² norm
    rw [hM]
    show Real.sqrt (∫ x in (0:ℝ)..1, (hfun b a L x - 0) ^ 2) ≤ _
    simp only [sub_zero]
    have h1 := int_sq_le_const hf.continuous (fun x _ => hoB x)
    have h2 : Real.sqrt (∫ x in (0:ℝ)..1, hfun b a L x ^ 2) ≤ 2 * a * B := by
      calc _ ≤ Real.sqrt ((2 * a * B) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * a * B := Real.sqrt_sq (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [rpow_neg_nat hLp, ha]; ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_remlower_H4
