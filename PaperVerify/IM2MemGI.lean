import PaperVerify.IM2SmoothGI

/-! # `s > 4` — membership of smooth examples in the classes -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

/-- a smooth bump: all orders of differentiability, zero outside `(0,1)`, positive integrals -/
lemma exists_bump_top : ∃ b : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n b) ∧
    (∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) ∧ 0 < ∫ x in (0:ℝ)..1, b x ^ 2 ∧
    0 < ∫ x in (0:ℝ)..1, b x := by
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hpos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x := fun x hx => f.pos_of_mem_ball (by
    show dist x (1/2) < 1/2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  refine ⟨f, fun n => f.contDiff, fun t ht => ?_, ?_, ?_⟩
  · apply f.zero_of_le_dist
    show (1/2:ℝ) ≤ dist t (1/2)
    rw [Real.dist_eq]
    by_contra hlt
    push_neg at hlt
    rw [abs_lt] at hlt
    exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((f.continuous.pow 2).intervalIntegrable 0 1) (fun x hx => ?_) zero_lt_one
    have := hpos x hx
    positivity
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (f.continuous.intervalIntegrable 0 1) hpos zero_lt_one

/-- the constant in the norm bound for the class `s = p + 4 + σ` -/
noncomputable def Gc (p : ℕ) (σ : ℝ) : ℝ := ((p:ℝ) + 5) + 2 * (1 / (2 - 2 * σ) + 4 / (2 * σ))

lemma Gc_pos (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 0 < Gc p σ := by
  have h1 : 0 < 2 - 2 * σ := by linarith
  unfold Gc; positivity

theorem smoothG_mem {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) (lb : ∀ x, μ ≤ 1 + f x) {E K u : ℝ} (hK : 0 < K)
    (hu : u = K ^ σ) (hu1 : 1 ≤ u)
    (hE : ∀ j, j ≤ p + 4 → ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j f x| ≤ E / u)
    (hE' : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv (p + 5) f x| ≤ E * K / u)
    (hGE : Gc p σ * E ^ 2 ≤ R ^ 2) :
    ∃ M : MedG p σ, M.InZG μ (tow0G p σ) R ∧ M.toMed.q = f ∧
      diffNG (med0G p σ hμ hμ1) M ≤ Gc p σ * E ^ 2 := by
  have hu0 : 0 < u := by linarith
  have h := towOfG_nsq_le hσ0 hσ1 hf (ρ := 1 / K) (by positivity) hE hE'
  rw [(rho_pows hK).1, (rho_pows hK).2, ← hu] at h
  have hE2 : (E / u) ^ 2 ≤ E ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg E, one_le_pow₀ hu1 (n := 2)]
  have hp5 : (0:ℝ) ≤ (p:ℝ) + 5 := by positivity
  have hn : (towOfG hσ0 hσ1 f hf).nsq ≤ Gc p σ * E ^ 2 := by
    refine h.trans ?_
    have h1 : (2:ℝ) - 2 * σ ≠ 0 := by linarith
    have e : 2 * ((E * K / u) ^ 2 * (u ^ 2 / K ^ 2 / (2 - 2 * σ)) +
        (2 * (E / u)) ^ 2 * (u ^ 2 / (2 * σ))) =
        2 * (1 / (2 - 2 * σ) + 4 / (2 * σ)) * E ^ 2 := by
      field_simp
      ring
    rw [e]
    unfold Gc
    nlinarith [mul_le_mul_of_nonneg_left hE2 hp5]
  refine ⟨smoothG hσ0 hσ1 f hf h0 hμ lb, ⟨hμ, lb, ?_⟩, rfl, ?_⟩
  · show (TowG.sub (tow0G p σ) (towOfG hσ0 hσ1 f hf)).nsq ≤ R ^ 2
    rw [sub_tow0G]; exact hn.trans hGE
  · show (TowG.sub (tow0G p σ) (towOfG hσ0 hσ1 f hf)).nsq ≤ _
    rw [sub_tow0G]; exact hn

theorem smoothI_mem {p : ℕ} {μ R : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((p + 5 : ℕ) : WithTop ℕ∞) f)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → f t = 0) (lb : ∀ x, μ ≤ 1 + f x) {E : ℝ}
    (hE : ∀ j, j ≤ p + 5 → ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j f x| ≤ E)
    (hGE : ((p:ℝ) + 6) * E ^ 2 ≤ R ^ 2) :
    ∃ M : MedI p, M.InZI μ (tow0I p) R ∧ M.toMed.q = f ∧
      diffNI (med0I p hμ hμ1) M ≤ ((p:ℝ) + 6) * E ^ 2 := by
  have hn := towOfI_nsq_le hf hE
  refine ⟨smoothI f hf h0 hμ lb, ⟨hμ, lb, ?_⟩, rfl, ?_⟩
  · show (TowI.sub (tow0I p) (towOfI f hf)).nsq ≤ R ^ 2
    rw [sub_tow0I]; exact hn.trans hGE
  · show (TowI.sub (tow0I p) (towOfI f hf)).nsq ≤ _
    rw [sub_tow0I]; exact hn

/-- abstract form of "the factor cannot be improved" -/
theorem no_o_abs {ι : Type} (Lf Nf : ι → ℝ) (Df : ι → ℝ → ℂ) (inZ : ι → Prop) (uf Pf : ℝ → ℝ)
    (hu : Tendsto uf atTop atTop) (hpos : ∀ K : ℝ, 1 ≤ K → 0 < uf K ∧ 0 < Pf K)
    (hN0 : ∀ M, 0 ≤ Nf M)
    (hex : ∃ c1 C K0 : ℝ, 0 < c1 ∧ 0 ≤ C ∧ 1 ≤ K0 ∧ ∀ K : ℝ, K0 ≤ K → ∃ M : ι, inZ M ∧
      c1 / Pf K ≤ Lf M ∧ Nf M ≤ C ∧ ∀ k ∈ Ioc 0 K, ‖Df M k‖ ≤ C / (uf K * Pf K)) :
    ¬ ∃ (Cs : ℝ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ K : ℝ, 1 ≤ K → ∀ M : ι, inZ M →
      ∀ S : ℝ, (∀ k ∈ Ioc 0 K, ‖Df M k‖ ≤ S) → Lf M ≤ Cs * S + ε K / Pf K * Nf M := by
  rintro ⟨Cs, ε, hε, H⟩
  obtain ⟨c1, C, K0, hc1, hC, hK0, hex⟩ := hex
  have ev1 : ∀ᶠ K in atTop, |ε K| * (C + 1) < c1 / 2 := by
    have h := hε.abs.mul_const (C + 1)
    have h0 : |(0:ℝ)| * (C + 1) < c1 / 2 := by rw [abs_zero, zero_mul]; positivity
    exact (tendsto_order.1 h).2 _ h0
  have ev2 : ∀ᶠ K : ℝ in atTop, |Cs| * (C + 1) < c1 / 2 * uf K := by
    filter_upwards [hu.eventually_gt_atTop (|Cs| * (C + 1) / (c1 / 2))] with K hK
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < c1 / 2)).1 hK
    linarith
  obtain ⟨K, h1, h2, h3⟩ := (ev1.and (ev2.and (eventually_ge_atTop K0))).exists
  obtain ⟨M, hZ, hL, hN, hDb⟩ := hex K h3
  have hK1 : 1 ≤ K := hK0.trans h3
  have hH := H K hK1 M hZ _ hDb
  exact no_o_arith2 hC (hpos K hK1).1 (hpos K hK1).2 hL (hN0 M) hN rfl hH h1 h2

end PaperVerify.IM2

#print axioms PaperVerify.IM2.smoothG_mem
#print axioms PaperVerify.IM2.smoothI_mem
#print axioms PaperVerify.IM2.no_o_abs
