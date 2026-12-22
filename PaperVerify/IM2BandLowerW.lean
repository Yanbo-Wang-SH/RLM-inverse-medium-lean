import PaperVerify.IM2SmoothW

/-! # thm:bandlower for integer `s = p + 4` with a weak top derivative (generated from the case
`s = p + 4 + σ`). -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- the example of thm:bandlower on the class `s = p + 4` -/
theorem bandlower_example_W {p : ℕ} {μ R : ℝ} (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) {b : ℝ → ℝ} (hb : ∀ n : ℕ, ContDiff ℝ n b)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) (hβ : 0 < ∫ x in (0:ℝ)..1, b x ^ 2) :
    ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : MedW p,
      M.InZW μ (tow0W p) R ∧
      c1 / (K ^ (p + 4)) ≤ L2d M.toMed (med0W p hμ hμ1.le).toMed ∧
      Real.sqrt (diffNW (med0W p hμ hμ1.le) M) ≤ C ∧
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ C / (K * K ^ (p + 4))) ∧
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤
        C / (K * K ^ (p + 4))) := by
  obtain ⟨B, hB0, hB⟩ := exists_B_n (n := p + 4) (hb (p + 4))
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ∫ x in (0:ℝ)..1, b x ^ 2 := ⟨_, rfl⟩
  rw [← hβdef] at hβ
  have hG0 : (0:ℝ) < (p:ℝ) + 5 := by positivity
  have hsG : 0 < Real.sqrt (((p:ℝ) + 5)) := Real.sqrt_pos.2 hG0
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = 8 ^ (p + 4) := ⟨_, rfl⟩
  have hE01 : 1 ≤ E0 := by rw [hE0]; exact one_le_pow₀ (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))) / (E0 * (B + 1)) :=
    ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))) := lt_min (by linarith) (by positivity)
  have hD0 : 0 < E0 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD0
  have hcD : c * (E0 * (B + 1)) = min (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hcB0 : 0 ≤ c * B := by positivity
  have hEcB : E0 * (c * B) ≤ c * (E0 * (B + 1)) := by nlinarith [mul_pos hc (by linarith : 0 < E0)]
  have hcB1 : c * B ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / Real.sqrt (((p:ℝ) + 5)))
    nlinarith
  have hGE : ((p:ℝ) + 5) * (E0 * (c * B)) ^ 2 ≤ R ^ 2 := by
    have h1 : E0 * (c * B) ≤ R / Real.sqrt (((p:ℝ) + 5)) := by
      have := min_le_right (1 - μ) (R / Real.sqrt (((p:ℝ) + 5))); linarith
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ E0 * (c * B)) h1 2
    rw [div_pow, Real.sq_sqrt hG0.le, le_div_iff₀ hG0] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrW (tow0W p) R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (Med.Ebar μ Q ^ 2 / μ) ^ 3 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  refine ⟨c * Real.sqrt β / 2, Real.sqrt (((p:ℝ) + 5)) * (E0 * (c * B)) + (Cr * (c * B) ^ 2 + c * B),
    max 1 (B ^ 2 / (2 * β)), by positivity, by positivity, le_max_left _ _, ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hKβ : B ^ 2 / (4 * K) ≤ β / 2 := by
    have h1 : B ^ 2 / (2 * β) ≤ K := (le_max_right _ _).trans hK
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = K ^ (p + 4) := ⟨_, rfl⟩
  rw [← hP]
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hK1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / P := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ c := by rw [ha]; exact div_le_self hc.le hP1
  have haK : a * K ^ (p + 4) = c := by rw [ha, hP]; field_simp
  have hf := osc_contDiff_n (hb (p + 4)) a K
  have hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDeriv j (osc b a K) x| ≤ E0 * (c * B) := fun j hj x hx => by
    refine (osc_bounds_n (hb (p + 4)) hB ha0 hK1 hj hx).trans ?_
    have h1 : a * K ^ j ≤ a * K ^ (p + 4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 hj) ha0
    rw [haK] at h1
    rw [← hE0]
    calc E0 * B * (a * K ^ j) ≤ E0 * B * c :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = E0 * (c * B) := by ring
  have hbB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B := fun x hx => by
    have := hB 0 (by omega) x hx
    rwa [iteratedDeriv_zero] at this
  have hd1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B := fun x hx => by
    have := hB 1 (by omega) x hx
    rwa [iteratedDeriv_one] at this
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
    linarith
  obtain ⟨M, hZM, hq, hdN⟩ := smoothW_mem hμ hμ1.le hf (osc_zero h0 a K) hlb hE hGE
  have hz0 : (med0W p hμ hμ1.le).InZ μ Q := by
    rw [hQ]; exact MedW.InZW.toInZ _ (med0W_mem p hμ hμ1.le)
  have hzM : M.InZ μ Q := by rw [hQ]; exact MedW.InZW.toInZ _ hZM
  obtain ⟨c1', c2', c3'⟩ := band_core hz0 hzM (fun _ => rfl) (hb 4) h0 hbB hd1
    (hB 2 (by omega)) hq ha0 hK1 hβdef hKβ
  rw [← hCr] at c3'
  have hK3 : K ^ 3 * K ≤ P := by
    rw [hP, show K ^ 3 * K = K ^ 4 by ring]
    exact pow_le_pow_right₀ hK1 (by omega)
  obtain ⟨d1, d2⟩ := band_data_le ha hc.le hB0 hCr0 hK0 le_rfl hP0 hK1 hK3
  have hsG0 : 0 ≤ Real.sqrt (((p:ℝ) + 5)) * (E0 * (c * B)) := by positivity
  have hmono : (Cr * (c * B) ^ 2 + c * B) / (K * P) ≤
      (Real.sqrt (((p:ℝ) + 5)) * (E0 * (c * B)) + (Cr * (c * B) ^ 2 + c * B)) / (K * P) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨M, hZM, ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · refine le_trans (le_of_eq ?_) c1'
    rw [ha]; ring
  · have h1 := Real.sqrt_le_sqrt hdN
    rw [Real.sqrt_mul hG0.le, Real.sqrt_sq (by positivity)] at h1
    have : 0 ≤ Cr * (c * B) ^ 2 + c * B := by positivity
    linarith
  · exact ((c2' k hk).trans d1).trans hmono
  · exact ((c3' k hk).trans d2).trans hmono

/-- **thm:bandlower** on the class `s = p + 4` (data difference); the factor
`K^{-s} = K^{-(p+5)}` cannot be replaced by `ε(K) K^{-s}` with `ε(K) → 0`. -/
theorem thm_bandlower_W {p : ℕ} {μ R : ℝ} (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedW p,
      M.InZW μ (tow0W p) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ S) →
      L2d M.toMed (med0W p hμ hμ1.le).toMed ≤
        Cs * S + ε K / (K ^ (p + 4)) *
          Real.sqrt (diffNW (med0W p hμ hμ1.le) M) := by
  obtain ⟨b, hb, h0, hβ, -⟩ := exists_bump_top
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ :=
    bandlower_example_W (p := p) hμ hμ1 hR hb h0 hβ
  refine no_o_abs (fun M : MedW p => L2d M.toMed (med0W p hμ hμ1.le).toMed)
    (fun M => Real.sqrt (diffNW (med0W p hμ hμ1.le) M))
    (fun M k => Fdat M.q k - Fdat (fun _ => 0) k) (fun M => M.InZW μ (tow0W p) R)
    (fun K => K) (fun K => K ^ (p + 4)) tendsto_id
    (fun K hK => by
      have hK0 : 0 < K := by linarith
      exact ⟨hK0, pow_pos hK0 _⟩)
    (fun M => Real.sqrt_nonneg _) ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, _, a5⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a5⟩

/-- **thm:bandlower** on the class `s = p + 4` (derivative `DF(0)h`). -/
theorem thm_bandlower_W_DF {p : ℕ} {μ R : ℝ} (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedW p,
      M.InZW μ (tow0W p) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ S) →
      L2d M.toMed (med0W p hμ hμ1.le).toMed ≤
        Cs * S + ε K / (K ^ (p + 4)) *
          Real.sqrt (diffNW (med0W p hμ hμ1.le) M) := by
  obtain ⟨b, hb, h0, hβ, -⟩ := exists_bump_top
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ :=
    bandlower_example_W (p := p) hμ hμ1 hR hb h0 hβ
  refine no_o_abs (fun M : MedW p => L2d M.toMed (med0W p hμ hμ1.le).toMed)
    (fun M => Real.sqrt (diffNW (med0W p hμ hμ1.le) M))
    (fun M k => DF (fun _ => 0) M.q k) (fun M => M.InZW μ (tow0W p) R)
    (fun K => K) (fun K => K ^ (p + 4)) tendsto_id
    (fun K hK => by
      have hK0 : 0 < K := by linarith
      exact ⟨hK0, pow_pos hK0 _⟩)
    (fun M => Real.sqrt_nonneg _) ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, a4, _⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a4⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_bandlower_W
#print axioms PaperVerify.IM2.thm_bandlower_W_DF
