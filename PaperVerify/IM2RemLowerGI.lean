import PaperVerify.IM2BandLowerI

/-! # thm:remlower for `s > 4`

Classes `s = p + 4 + σ` (`0 < σ < 1`) and `s = p + 5`: for `λ > 2 - 1/s` there is no `C` with
`‖F(h) - F(0) - DF(0)h‖_{Y_K} ≤ C ‖h‖₂^λ` for all `h ∈ Z`, `K ≥ 1`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma hfun_bounds {p : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) b) {B a L : ℝ}
    (hB : ∀ i ≤ p + 5, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B) (ha : 0 ≤ a) (hL : 2 ≤ L)
    {j : ℕ} (hj : j ≤ p + 5) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (hfun b a L) x| ≤ 8 ^ (p + 5) * B * (a * L ^ j) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by omega) x hx)
  have hL1 : 1 ≤ L := by linarith
  refine (hfun_iter_n (n := p + 5) hb hB ha hL hj hx).trans ?_
  have hLj : (1:ℝ) ≤ L ^ j := one_le_pow₀ hL1
  have h4 : (4:ℝ) ^ j ≤ 4 ^ (p + 5) := pow_le_pow_right₀ (by norm_num) hj
  have h48 : 2 * (4:ℝ) ^ (p + 5) ≤ 8 ^ (p + 5) := by
    rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow]
    have : (2:ℝ) ≤ 2 ^ (p + 5) := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4p : (0:ℝ) < 4 ^ (p + 5) := by positivity
    nlinarith
  have e : 2 ^ j * (2 * L) ^ j = (4:ℝ) ^ j * L ^ j := by
    rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have h1 : 1 + 2 ^ j * (2 * L) ^ j ≤ 8 ^ (p + 5) * L ^ j := by
    rw [e]
    have h4j : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have : (4:ℝ) ^ j * L ^ j ≤ 4 ^ (p + 5) * L ^ j :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h5 : (1:ℝ) ≤ 4 ^ (p + 5) * L ^ j := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h48 (by positivity : (0:ℝ) ≤ L ^ j)]
  calc a * B * (1 + 2 ^ j * (2 * L) ^ j) ≤ a * B * (8 ^ (p + 5) * L ^ j) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 ^ (p + 5) * B * (a * L ^ j) := by ring

/-- the constants shared by the two cases -/
lemma remlower_consts {B β₁ Cr : ℝ} (hB0 : 0 ≤ B) (hβ : 0 < β₁) (hCr : 0 ≤ Cr) :
    ∃ τ d : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < d ∧ d ≤ 1 ∧ 48 * B ^ 2 * d ≤ β₁ ^ 2 ∧
      32 * Cr ^ 2 * B ^ 2 * (16 * Cr ^ 2 * B ^ 2 + 4 * B) * τ ≤ β₁ ^ 2 / 32 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 32 * Cr ^ 2 * B ^ 2 * (16 * Cr ^ 2 * B ^ 2 + 4 * B) := ⟨_, rfl⟩
  have hDn : 0 ≤ D := by rw [hD]; positivity
  refine ⟨min 1 (β₁ ^ 2 / (32 * (D + 1))), min 1 (β₁ ^ 2 / (48 * (B ^ 2 + 1))),
    lt_min one_pos (by positivity), min_le_left _ _, lt_min one_pos (by positivity),
    min_le_left _ _, ?_, ?_⟩
  · have h1 : min 1 (β₁ ^ 2 / (48 * (B ^ 2 + 1))) ≤ β₁ ^ 2 / (48 * (B ^ 2 + 1)) :=
      min_le_right _ _
    have h2 : 0 < min 1 (β₁ ^ 2 / (48 * (B ^ 2 + 1))) := lt_min one_pos (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  · rw [← hD]
    have h1 : min 1 (β₁ ^ 2 / (32 * (D + 1))) ≤ β₁ ^ 2 / (32 * (D + 1)) := min_le_right _ _
    have h2 : 0 < min 1 (β₁ ^ 2 / (32 * (D + 1))) := lt_min one_pos (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

theorem thm_remlower_G {p : ℕ} {σ μ R lam : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) (hlam : 2 - 1 / ((p:ℝ) + 4 + σ) < lam) :
    ¬ ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K → ∀ M : MedG p σ, M.InZG μ (tow0G p σ) R →
      Yn K (Rem (med0G p σ hμ hμ1.le).toMed M.toMed) ≤
        C * L2d M.toMed (med0G p σ hμ hμ1.le).toMed ^ lam := by
  rintro ⟨Cc, H⟩
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨b, hb, h0, -, hβpos⟩ := exists_bump_top
  obtain ⟨B, hB0, hB⟩ := exists_B_n (n := p + 5) (hb (p + 5))
  obtain ⟨β₁, hβ⟩ : ∃ β₁ : ℝ, β₁ = ∫ x in (0:ℝ)..1, b x := ⟨_, rfl⟩
  rw [← hβ] at hβpos
  have hbB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B := fun x hx => by
    have := hB 0 (by omega) x hx
    rwa [iteratedDeriv_zero] at this
  have hd1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B := fun x hx => by
    have := hB 1 (by omega) x hx
    rwa [iteratedDeriv_one] at this
  have hG0 := Gc_pos p hσ0 hσ1
  have hsG : 0 < Real.sqrt (Gc p σ) := Real.sqrt_pos.2 hG0
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = 8 ^ (p + 5) := ⟨_, rfl⟩
  have hE01 : 1 ≤ E0 := by rw [hE0]; exact one_le_pow₀ (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = min (1 - μ) (R / Real.sqrt (Gc p σ)) / (2 * E0 * (B + 1)) := ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / Real.sqrt (Gc p σ)) := lt_min (by linarith) (by positivity)
  have hD0 : 0 < 2 * E0 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD0
  have hcD : c * (2 * E0 * (B + 1)) = min (1 - μ) (R / Real.sqrt (Gc p σ)) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hcB0 : 0 ≤ c * B := by positivity
  have hEcB : E0 * (c * B) ≤ c * (2 * E0 * (B + 1)) := by
    nlinarith [mul_pos hc (by linarith : 0 < E0), mul_nonneg hcB0 (by linarith : (0:ℝ) ≤ E0)]
  have hcB1 : 2 * (c * B) ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / Real.sqrt (Gc p σ))
    nlinarith [mul_pos hc (by linarith : 0 < E0), mul_nonneg hcB0 (by linarith : (0:ℝ) ≤ E0 - 1)]
  have hGE : Gc p σ * (E0 * (c * B)) ^ 2 ≤ R ^ 2 := by
    have h1 : E0 * (c * B) ≤ R / Real.sqrt (Gc p σ) := by
      have := min_le_right (1 - μ) (R / Real.sqrt (Gc p σ)); linarith
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ E0 * (c * B)) h1 2
    rw [div_pow, Real.sq_sqrt hG0.le, le_div_iff₀ hG0] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrG (tow0G p σ) R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = Med.Ebar μ Q ^ 2 / μ := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  obtain ⟨τ, d, hτ0, hτ1, hd0, hd1', hdB, hDτ⟩ := remlower_consts hB0 hβpos hCr0
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = Real.sqrt (d * β₁ ^ 4 * c ^ 4 / 32768) := ⟨_, rfl⟩
  have hs20 : 0 < s2 := by rw [hs2]; exact Real.sqrt_pos.2 (by positivity)
  have hlam' : 2 * (p:ℝ) + 7 + 2 * σ < lam * ((p:ℝ) + 4 + σ) := by
    have h3 : 0 < (p:ℝ) + 4 + σ := by positivity
    have e : 2 - 1 / ((p:ℝ) + 4 + σ) = (2 * (p:ℝ) + 7 + 2 * σ) / ((p:ℝ) + 4 + σ) := by
      field_simp; ring
    rw [e, div_lt_iff₀ h3] at hlam
    exact hlam
  have hlam0 : 0 ≤ lam := by
    have : 0 < 1 / ((p:ℝ) + 4 + σ) := by positivity
    have : 1 / ((p:ℝ) + 4 + σ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  refine remlower_contra (p := 2 * (p:ℝ) + 7 + 2 * σ) (e := (p:ℝ) + 4 + σ) (lam := lam)
    (s2 := s2) (C0 := 2 * (c * B)) (Cc := Cc)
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
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = u * L ^ (p + 4) := ⟨_, rfl⟩
  have hLp4 : (1:ℝ) ≤ L ^ (p + 4) := one_le_pow₀ hL1
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / P := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ c := by rw [ha]; exact div_le_self hc.le hP1
  have haL : a * L ^ (p + 4) = c / u := by rw [ha, hP]; field_simp
  have hL3a : L ^ 3 * a ≤ τ := by
    have h1 : L ^ 3 * a ≤ L ^ (p + 4) * a :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha0
    have h2 : L ^ (p + 4) * a = c / u := by rw [mul_comm]; exact haL
    have h3 : c / u ≤ τ := by rw [div_le_iff₀ hu0]; exact hLτ
    linarith
  have hf := hfun_contDiff_n (hb (p + 5)) a L
  have hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDeriv j (hfun b a L) x| ≤ E0 * (c * B) / u := fun j hj x hx => by
    refine (hfun_bounds (hb (p + 5)) hB ha0 hL2 (by omega) hx).trans ?_
    have h1 : a * L ^ j ≤ a * L ^ (p + 4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hj) ha0
    rw [haL] at h1
    rw [← hE0]
    calc E0 * B * (a * L ^ j) ≤ E0 * B * (c / u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = E0 * (c * B) / u := by ring
  have hE' : ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDeriv (p + 5) (hfun b a L) x| ≤ E0 * (c * B) * L / u := fun x hx => by
    refine (hfun_bounds (hb (p + 5)) hB ha0 hL2 le_rfl hx).trans (le_of_eq ?_)
    rw [← hE0, pow_succ, ← mul_assoc a, haL]; ring
  have hoB : ∀ x, |hfun b a L x| ≤ 2 * a * B := fun x => by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · exact hfun_abs_le hbB ha0 (Ioo_subset_Icc_self hx)
    · rw [hfun_zero h0 a L x hx, abs_zero]; positivity
  have hlb : ∀ x, μ ≤ 1 + hfun b a L x := fun x => by
    have h1 := (abs_le.1 (hoB x)).1
    have h2 : a * B ≤ c * B := mul_le_mul_of_nonneg_right hac hB0
    linarith
  obtain ⟨M, hZM, hq, -⟩ := smoothG_mem hσ0 hσ1 hμ hμ1.le hf (hfun_zero h0 a L) hlb hLp hu hu1
    hE hE' hGE
  have hz0 : (med0G p σ hμ hμ1.le).InZ μ Q := by
    rw [hQ]; exact MedG.InZG.toInZ _ (med0G_mem p σ hμ hμ1.le)
  have hzM : M.InZ μ Q := by rw [hQ]; exact MedG.InZG.toInZ _ hZM
  have eu5 : L ^ (-(2 * (p:ℝ) + 7 + 2 * σ)) = 1 / (u ^ 2 * L ^ (2 * p + 7)) := by
    rw [Real.rpow_neg hLp.le,
      show 2 * (p:ℝ) + 7 + 2 * σ = σ + σ + ((2 * p + 7 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hLp, Real.rpow_add hLp, Real.rpow_natCast, ← hu, one_div]
    ring_nf
  have eu3 : L ^ (-((p:ℝ) + 4 + σ)) = 1 / P := by
    rw [Real.rpow_neg hLp.le, show (p:ℝ) + 4 + σ = σ + ((p + 4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hLp, Real.rpow_natCast, ← hu, ← hP, one_div]
  refine ⟨Yn (L + 1) (Rem (med0G p σ hμ hμ1.le).toMed M.toMed),
    L2d M.toMed (med0G p σ hμ hμ1.le).toMed, ?_, Real.sqrt_nonneg _, ?_,
    H (L + 1) (by linarith only [hL2]) M hZM⟩
  · have hlow := Ysq_rem_lower hz0 hzM (fun _ => rfl) (hb 4) h0 hbB hd1 hq ha0 hL2 hβ hd0 hd1'
      hdB hLbig hτ1 hL3a (by rw [← hCr]; exact hDτ)
    have hYs : (s2 * L ^ (-(2 * (p:ℝ) + 7 + 2 * σ))) ^ 2 ≤
        Ysq (L + 1) (Rem (med0G p σ hμ hμ1.le).toMed M.toMed) := by
      refine le_trans (le_of_eq ?_) hlow
      rw [eu5, mul_pow, hs2, Real.sq_sqrt (by positivity), ha, hP]
      field_simp
      ring
    unfold Yn
    exact (Real.le_sqrt' (by positivity)).2 hYs
  · show Real.sqrt (∫ x in (0:ℝ)..1, (M.toMed.q x - 0) ^ 2) ≤ _
    rw [hq]
    simp only [sub_zero]
    have h1 := int_sq_le_const hf.continuous (fun x _ => hoB x)
    have h2 : Real.sqrt (∫ x in (0:ℝ)..1, hfun b a L x ^ 2) ≤ 2 * a * B := by
      calc _ ≤ Real.sqrt ((2 * a * B) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * a * B := Real.sqrt_sq (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [eu3, ha]; ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_remlower_G
