import PaperVerify.IM2MemGI

/-! # thm:bandlower for `s > 4`

Classes `s = p + 4 + σ` (`0 < σ < 1`) and `s = p + 5`; reference `0`, radius `R > 0`,
`0 < μ < 1`; `h_K = c K^{-s} b(x) cos(4Kx)`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma osc_bounds {p : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) b) {B a K : ℝ}
    (hB : ∀ i ≤ p + 5, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B) (ha : 0 ≤ a) (hK : 1 ≤ K)
    {j : ℕ} (hj : j ≤ p + 5) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (osc b a K) x| ≤ 8 ^ (p + 5) * B * (a * K ^ j) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by omega) x hx)
  refine (osc_iter_n (n := p + 5) hb hB ha hK hj hx).trans ?_
  have e : a * (2 ^ j * B * (4 * K) ^ j) = 8 ^ j * B * (a * K ^ j) := by
    rw [mul_pow, show (8:ℝ) = 2 * 4 by norm_num, mul_pow]; ring
  rw [e]
  have h8 : (8:ℝ) ^ j ≤ 8 ^ (p + 5) := pow_le_pow_right₀ (by norm_num) hj
  have : 0 ≤ B * (a * K ^ j) := by positivity
  nlinarith

lemma band_data_le {a c B K u P Cr : ℝ} (ha : a = c / P) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hCr : 0 ≤ Cr) (hu0 : 0 < u) (huK : u ≤ K) (hP : 0 < P) (hK1 : 1 ≤ K)
    (hK3 : K ^ 3 * u ≤ P) :
    a * B / (4 * K) ≤ (Cr * (c * B) ^ 2 + c * B) / (u * P) ∧
    K ^ 3 * Cr * (a * B) ^ 2 + a * B / (4 * K) ≤ (Cr * (c * B) ^ 2 + c * B) / (u * P) := by
  have hK0 : 0 < K := by linarith
  have hcB : 0 ≤ c * B := mul_nonneg hc hB
  have t1 : a * B / (4 * K) ≤ c * B / (u * P) := by
    rw [ha, div_mul_eq_mul_div, div_div]
    exact div_le_div_of_nonneg_left hcB (by positivity) (by nlinarith)
  have t2 : K ^ 3 * Cr * (a * B) ^ 2 ≤ Cr * (c * B) ^ 2 / (u * P) := by
    rw [ha, le_div_iff₀ (by positivity)]
    have e : K ^ 3 * Cr * (c / P * B) ^ 2 * (u * P) = Cr * (c * B) ^ 2 * (K ^ 3 * u / P) := by
      field_simp
    rw [e]
    have h1 : K ^ 3 * u / P ≤ 1 := by rw [div_le_one hP]; exact hK3
    have h2 : 0 ≤ Cr * (c * B) ^ 2 := by positivity
    nlinarith
  have t3 : 0 ≤ Cr * (c * B) ^ 2 / (u * P) := by positivity
  constructor
  · rw [add_div]; linarith
  · rw [add_div]; linarith

/-- the example of thm:bandlower on the class `s = p + 4 + σ` -/
theorem bandlower_example_G {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) {b : ℝ → ℝ} (hb : ∀ n : ℕ, ContDiff ℝ n b)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) (hβ : 0 < ∫ x in (0:ℝ)..1, b x ^ 2) :
    ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : MedG p σ,
      M.InZG μ (tow0G p σ) R ∧
      c1 / (K ^ σ * K ^ (p + 4)) ≤ L2d M.toMed (med0G p σ hμ hμ1.le).toMed ∧
      Real.sqrt (diffNG (med0G p σ hμ hμ1.le) M) ≤ C ∧
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ C / (K ^ σ * (K ^ σ * K ^ (p + 4)))) ∧
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤
        C / (K ^ σ * (K ^ σ * K ^ (p + 4)))) := by
  obtain ⟨B, hB0, hB⟩ := exists_B_n (n := p + 5) (hb (p + 5))
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ∫ x in (0:ℝ)..1, b x ^ 2 := ⟨_, rfl⟩
  rw [← hβdef] at hβ
  have hG0 := Gc_pos p hσ0 hσ1
  have hsG : 0 < Real.sqrt (Gc p σ) := Real.sqrt_pos.2 hG0
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = 8 ^ (p + 5) := ⟨_, rfl⟩
  have hE01 : 1 ≤ E0 := by rw [hE0]; exact one_le_pow₀ (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 - μ) (R / Real.sqrt (Gc p σ)) / (E0 * (B + 1)) :=
    ⟨_, rfl⟩
  have hm : 0 < min (1 - μ) (R / Real.sqrt (Gc p σ)) := lt_min (by linarith) (by positivity)
  have hD0 : 0 < E0 * (B + 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; exact div_pos hm hD0
  have hcD : c * (E0 * (B + 1)) = min (1 - μ) (R / Real.sqrt (Gc p σ)) := by
    rw [hcdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hcB0 : 0 ≤ c * B := by positivity
  have hEcB : E0 * (c * B) ≤ c * (E0 * (B + 1)) := by nlinarith [mul_pos hc (by linarith : 0 < E0)]
  have hcB1 : c * B ≤ 1 - μ := by
    have := min_le_left (1 - μ) (R / Real.sqrt (Gc p σ))
    nlinarith
  have hGE : Gc p σ * (E0 * (c * B)) ^ 2 ≤ R ^ 2 := by
    have h1 : E0 * (c * B) ≤ R / Real.sqrt (Gc p σ) := by
      have := min_le_right (1 - μ) (R / Real.sqrt (Gc p σ)); linarith
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ E0 * (c * B)) h1 2
    rw [div_pow, Real.sq_sqrt hG0.le, le_div_iff₀ hG0] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrG (tow0G p σ) R := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (Med.Ebar μ Q ^ 2 / μ) ^ 3 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  refine ⟨c * Real.sqrt β / 2, Real.sqrt (Gc p σ) * (E0 * (c * B)) + (Cr * (c * B) ^ 2 + c * B),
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
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = u * K ^ (p + 4) := ⟨_, rfl⟩
  rw [← hP]
  have hKp : (1:ℝ) ≤ K ^ (p + 4) := one_le_pow₀ hK1
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / P := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hac : a ≤ c := by rw [ha]; exact div_le_self hc.le hP1
  have haK : a * K ^ (p + 4) = c / u := by rw [ha, hP]; field_simp
  have hf := osc_contDiff_n (hb (p + 5)) a K
  have hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDeriv j (osc b a K) x| ≤ E0 * (c * B) / u := fun j hj x hx => by
    refine (osc_bounds (hb (p + 5)) hB ha0 hK1 (by omega) hx).trans ?_
    have h1 : a * K ^ j ≤ a * K ^ (p + 4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 hj) ha0
    rw [haK] at h1
    rw [← hE0]
    calc E0 * B * (a * K ^ j) ≤ E0 * B * (c / u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = E0 * (c * B) / u := by ring
  have hE' : ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDeriv (p + 5) (osc b a K) x| ≤ E0 * (c * B) * K / u := fun x hx => by
    refine (osc_bounds (hb (p + 5)) hB ha0 hK1 le_rfl hx).trans (le_of_eq ?_)
    rw [← hE0, pow_succ, ← mul_assoc a, haK]; ring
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
  obtain ⟨M, hZM, hq, hdN⟩ := smoothG_mem hσ0 hσ1 hμ hμ1.le hf (osc_zero h0 a K) hlb hK0 hu hu1
    hE hE' hGE
  have hz0 : (med0G p σ hμ hμ1.le).InZ μ Q := by
    rw [hQ]; exact MedG.InZG.toInZ _ (med0G_mem p σ hμ hμ1.le)
  have hzM : M.InZ μ Q := by rw [hQ]; exact MedG.InZG.toInZ _ hZM
  obtain ⟨c1', c2', c3'⟩ := band_core hz0 hzM (fun _ => rfl) (hb 4) h0 hbB hd1
    (hB 2 (by omega)) hq ha0 hK1 hβdef hKβ
  rw [← hCr] at c3'
  have hK3 : K ^ 3 * u ≤ P := by
    rw [hP, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (by omega)) hu0.le
  obtain ⟨d1, d2⟩ := band_data_le ha hc.le hB0 hCr0 hu0 huK hP0 hK1 hK3
  have hsG0 : 0 ≤ Real.sqrt (Gc p σ) * (E0 * (c * B)) := by positivity
  have hmono : (Cr * (c * B) ^ 2 + c * B) / (u * P) ≤
      (Real.sqrt (Gc p σ) * (E0 * (c * B)) + (Cr * (c * B) ^ 2 + c * B)) / (u * P) :=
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

/-- **thm:bandlower** on the class `s = p + 4 + σ` (data difference); the factor
`K^{-s} = 1/(K^σ K^{p+4})` cannot be replaced by `ε(K) K^{-s}` with `ε(K) → 0`. -/
theorem thm_bandlower_G {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedG p σ,
      M.InZG μ (tow0G p σ) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤ S) →
      L2d M.toMed (med0G p σ hμ hμ1.le).toMed ≤
        Cs * S + ε K / (K ^ σ * K ^ (p + 4)) *
          Real.sqrt (diffNG (med0G p σ hμ hμ1.le) M) := by
  obtain ⟨b, hb, h0, hβ, -⟩ := exists_bump_top
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ :=
    bandlower_example_G (p := p) hσ0 hσ1 hμ hμ1 hR hb h0 hβ
  refine no_o_abs (fun M : MedG p σ => L2d M.toMed (med0G p σ hμ hμ1.le).toMed)
    (fun M => Real.sqrt (diffNG (med0G p σ hμ hμ1.le) M))
    (fun M k => Fdat M.q k - Fdat (fun _ => 0) k) (fun M => M.InZG μ (tow0G p σ) R)
    (fun K => K ^ σ) (fun K => K ^ σ * K ^ (p + 4)) (tendsto_rpow_atTop hσ0)
    (fun K hK => by
      have hK0 : 0 < K := by linarith
      exact ⟨Real.rpow_pos_of_pos hK0 σ, mul_pos (Real.rpow_pos_of_pos hK0 σ) (pow_pos hK0 _)⟩)
    (fun M => Real.sqrt_nonneg _) ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, _, a5⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a5⟩

/-- **thm:bandlower** on the class `s = p + 4 + σ` (derivative `DF(0)h`). -/
theorem thm_bandlower_G_DF {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ)
    (hμ1 : μ < 1) (hR : 0 < R) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : MedG p σ,
      M.InZG μ (tow0G p σ) R → ∀ S : ℝ,
      (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ S) →
      L2d M.toMed (med0G p σ hμ hμ1.le).toMed ≤
        Cs * S + ε K / (K ^ σ * K ^ (p + 4)) *
          Real.sqrt (diffNG (med0G p σ hμ hμ1.le) M) := by
  obtain ⟨b, hb, h0, hβ, -⟩ := exists_bump_top
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ :=
    bandlower_example_G (p := p) hσ0 hσ1 hμ hμ1 hR hb h0 hβ
  refine no_o_abs (fun M : MedG p σ => L2d M.toMed (med0G p σ hμ hμ1.le).toMed)
    (fun M => Real.sqrt (diffNG (med0G p σ hμ hμ1.le) M))
    (fun M k => DF (fun _ => 0) M.q k) (fun M => M.InZG μ (tow0G p σ) R)
    (fun K => K ^ σ) (fun K => K ^ σ * K ^ (p + 4)) (tendsto_rpow_atTop hσ0)
    (fun K hK => by
      have hK0 : 0 < K := by linarith
      exact ⟨Real.rpow_pos_of_pos hK0 σ, mul_pos (Real.rpow_pos_of_pos hK0 σ) (pow_pos hK0 _)⟩)
    (fun M => Real.sqrt_nonneg _) ⟨c1, C, K0, hc1, hC, hK0, fun K hK => ?_⟩
  obtain ⟨M, a1, a2, a3, a4, _⟩ := hex K hK
  exact ⟨M, a1, a2, a3, a4⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.thm_bandlower_G
#print axioms PaperVerify.IM2.thm_bandlower_G_DF
