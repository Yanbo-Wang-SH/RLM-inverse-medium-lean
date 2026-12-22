import PaperVerify.IM2BandLowerW

/-! # thm:remlower for integer `s = p + 4` with a weak top derivative (generated from the case
`s = p + 4 + σ`): for `λ > 2 - 1/s` no bound `‖R‖_{Y_K} ≤ C ‖h‖₂^λ` on `Z`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

theorem thm_remlower_W {p : ℕ} {μ R lam : ℝ} (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) (hlam : 2 - 1 / ((p:ℝ) + 4) < lam) :
    ¬ ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K → ∀ M : MedW p, M.InZW μ (tow0W p) R →
      Yn K (Rem (med0W p hμ hμ1.le).toMed M.toMed) ≤
        C * L2d M.toMed (med0W p hμ hμ1.le).toMed ^ lam := by
  rintro ⟨Cc, H⟩
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨b, hb, h0, -, hβpos⟩ := exists_bump_top
  obtain ⟨B, hB0, hB⟩ := exists_B_n (n := p + 4) (hb (p + 4))
  obtain ⟨β₁, hβ⟩ : ∃ β₁ : ℝ, β₁ = ∫ x in (0:ℝ)..1, b x := ⟨_, rfl⟩
  rw [← hβ] at hβpos
  have hbB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B := fun x hx => by
    have := hB 0 (by omega) x hx
    rwa [iteratedDeriv_zero] at this
  have hd1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B := fun x hx => by
    have := hB 1 (by omega) x hx
    rwa [iteratedDeriv_one] at this
  have hG0 : (0:ℝ) < (p:ℝ) + 5 := by positivity
  have hsG : 0 < Real.sqrt (((p:ℝ) + 5)) := Real.sqrt_pos.2 hG0
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = 8 ^ (p + 4) := ⟨_, rfl⟩
  have hE01 : 1 ≤ E0 := by rw [hE0]; exact one_le_pow₀ (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = min (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))) / (2 * E0 * (B + 1)) := ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))) := lt_min (by linarith) (by positivity)
  have hD0 : 0 < 2 * E0 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD0
  have hcD : c * (2 * E0 * (B + 1)) = min (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hcB0 : 0 ≤ c * B := by positivity
  have hEcB : E0 * (c * B) ≤ c * (2 * E0 * (B + 1)) := by
    nlinarith [mul_pos hc (by linarith : 0 < E0), mul_nonneg hcB0 (by linarith : (0:ℝ) ≤ E0)]
  have hcB1 : 2 * (c * B) ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / Real.sqrt (((p:ℝ) + 5)))
    nlinarith [mul_pos hc (by linarith : 0 < E0), mul_nonneg hcB0 (by linarith : (0:ℝ) ≤ E0 - 1)]
  have hGE : ((p:ℝ) + 5) * (E0 * (c * B)) ^ 2 ≤ R ^ 2 := by
    have h1 : E0 * (c * B) ≤ R / Real.sqrt (((p:ℝ) + 5)) := by
      have := min_le_right (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))); linarith
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ E0 * (c * B)) h1 2
    rw [div_pow, Real.sq_sqrt hG0.le, le_div_iff₀ hG0] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrW (tow0W p) R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = Med.Ebar μ Q ^ 2 / μ := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  obtain ⟨τ, d, hτ0, hτ1, hd0, hd1', hdB, hDτ⟩ := remlower_consts hB0 hβpos hCr0
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = Real.sqrt (d * β₁ ^ 4 * c ^ 4 / 32768) := ⟨_, rfl⟩
  have hs20 : 0 < s2 := by rw [hs2]; exact Real.sqrt_pos.2 (by positivity)
  have hlam' : 2 * (p:ℝ) + 7 < lam * ((p:ℝ) + 4) := by
    have h3 : 0 < (p:ℝ) + 4 := by positivity
    have e : 2 - 1 / ((p:ℝ) + 4) = (2 * (p:ℝ) + 7) / ((p:ℝ) + 4) := by
      field_simp; ring
    rw [e, div_lt_iff₀ h3] at hlam
    exact hlam
  have hlam0 : 0 ≤ lam := by
    have : 0 < 1 / ((p:ℝ) + 4) := by positivity
    have : 1 / ((p:ℝ) + 4) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  refine remlower_contra (p := 2 * (p:ℝ) + 7) (e := (p:ℝ) + 4) (lam := lam)
    (s2 := s2) (C0 := 2 * (c * B)) (Cc := Cc)
    (L0 := max 2 (max (400 * B ^ 2 / β₁ ^ 2) (c / τ)))
    hs20 (by positivity) hlam0 hlam' ?_
  intro L hL0 _
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL0
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLbig : 400 * B ^ 2 ≤ β₁ ^ 2 * L := by
    have h1 : 400 * B ^ 2 / β₁ ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL0
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hLτ : c ≤ τ * L := by
    have h1 : c / τ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL0
    rw [div_le_iff₀ hτ0] at h1
    linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = L ^ (p + 4) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hL1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / P := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ c := by rw [ha]; exact div_le_self hc.le hP1
  have haL : a * L ^ (p + 4) = c := by rw [ha, hP]; field_simp
  have hL3a : L ^ 3 * a ≤ τ := by
    have e1 : L ^ 3 * a = c / L ^ (p + 1) := by
      rw [ha, hP, show p + 4 = 3 + (p + 1) by omega, pow_add]; field_simp
    have h1 : L ≤ L ^ (p + 1) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (p + 1) := pow_le_pow_right₀ hL1 (by omega)
    rw [e1, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hτ0.le
    linarith
  have hf := hfun_contDiff_n (hb (p + 4)) a L
  have hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDeriv j (hfun b a L) x| ≤ E0 * (c * B) := fun j hj x hx => by
    refine (hfun_bounds_n (by omega) (hb (p + 4)) hB ha0 hL2 hj hx).trans ?_
    have h1 : a * L ^ j ≤ a * L ^ (p + 4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hj) ha0
    rw [haL] at h1
    rw [← hE0]
    calc E0 * B * (a * L ^ j) ≤ E0 * B * c :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = E0 * (c * B) := by ring
  have hoB : ∀ x, |hfun b a L x| ≤ 2 * a * B := fun x => by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · exact hfun_abs_le hbB ha0 (Ioo_subset_Icc_self hx)
    · rw [hfun_zero h0 a L x hx, abs_zero]; positivity
  have hlb : ∀ x, μ ≤ 1 + hfun b a L x := fun x => by
    have h1 := (abs_le.1 (hoB x)).1
    have h2 : a * B ≤ c * B := mul_le_mul_of_nonneg_right hac hB0
    linarith
  obtain ⟨M, hZM, hq, -⟩ := smoothW_mem hμ hμ1.le hf (hfun_zero h0 a L) hlb hE hGE
  have hz0 : (med0W p hμ hμ1.le).InZ μ Q := by
    rw [hQ]; exact MedW.InZW.toInZ _ (med0W_mem p hμ hμ1.le)
  have hzM : M.InZ μ Q := by rw [hQ]; exact MedW.InZW.toInZ _ hZM
  have eu5 : L ^ (-(2 * (p:ℝ) + 7)) = 1 / L ^ (2 * p + 7) := by
    rw [Real.rpow_neg hLp.le,
      show 2 * (p:ℝ) + 7 = ((2 * p + 7 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div]
  have eu3 : L ^ (-((p:ℝ) + 4)) = 1 / P := by
    rw [Real.rpow_neg hLp.le, show (p:ℝ) + 4 = ((p + 4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← hP, one_div]
  refine ⟨Yn (L + 1) (Rem (med0W p hμ hμ1.le).toMed M.toMed),
    L2d M.toMed (med0W p hμ hμ1.le).toMed, ?_, Real.sqrt_nonneg _, ?_,
    H (L + 1) (by linarith only [hL2]) M hZM⟩
  · have hlow := Ysq_rem_lower hz0 hzM (fun _ => rfl) (hb 4) h0 hbB hd1 hq ha0 hL2 hβ hd0 hd1'
      hdB hLbig hτ1 hL3a (by rw [← hCr]; exact hDτ)
    have hYs : (s2 * L ^ (-(2 * (p:ℝ) + 7))) ^ 2 ≤
        Ysq (L + 1) (Rem (med0W p hμ hμ1.le).toMed M.toMed) := by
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

#print axioms PaperVerify.IM2.thm_remlower_W
