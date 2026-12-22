import PaperVerify.IM2SemM

/-! # completeness of `L²(0,1)` in terms of interval integrals

A sequence that is Cauchy in `L²(0,1)` converges in `L²` to a measurable function, and a
subsequence converges almost everywhere. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

theorem L2_cauchy_limit {g : ℕ → ℝ → ℝ}
    (hi : ∀ n, IntervalIntegrable (g n) volume 0 1)
    (hi2 : ∀ n, IntervalIntegrable (fun x => g n x ^ 2) volume 0 1)
    (hC : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∫ x in (0:ℝ)..1, (g n x - g k x) ^ 2 ≤ ε) :
    ∃ h : ℝ → ℝ, Measurable h ∧ IntervalIntegrable h volume 0 1 ∧
      IntervalIntegrable (fun x => h x ^ 2) volume 0 1 ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∫ x in (0:ℝ)..1, (g n x - h x) ^ 2 ≤ ε) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)),
        Tendsto (fun n => g (φ n) x) atTop (𝓝 (h x)) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1) : Measure ℝ) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Ioc_lt_top⟩
  have hmem : ∀ n, MemLp (g n) 2 (volume.restrict (Ioc (0:ℝ) 1)) := fun n =>
    (memLp_two_iff_integrable_sq (hi n).1.aestronglyMeasurable).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hi2 n))
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) 1)),
      ∀ n, u n = (hmem n).toLp (g n) := ⟨fun n => _, fun n => rfl⟩
  have hnorm : ∀ n k, ‖u n - u k‖ ^ 2 = ∫ x in (0:ℝ)..1, (g n x - g k x) ^ 2 := fun n k => by
    have e : u n - u k = ((hmem n).sub (hmem k)).toLp (g n - g k) := by
      rw [hu, hu]; exact (MemLp.toLp_sub _ _).symm
    rw [← real_inner_self_eq_norm_sq, e, inner_toLp, int_self]
    rfl
  have hcau : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hC ((ε / 2) ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm n hn
    rw [← hnorm] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    rw [dist_eq_norm]
    linarith
  obtain ⟨hE, hlim⟩ := cauchySeq_tendsto_of_complete hcau
  have hmh : MemLp (hE : ℝ → ℝ) 2 (volume.restrict (Ioc (0:ℝ) 1)) := Lp.memLp hE
  have eh : hmh.toLp (hE : ℝ → ℝ) = hE := Lp.toLp_coeFn hE hmh
  have hnorm2 : ∀ n, ‖u n - hE‖ ^ 2 = ∫ x in (0:ℝ)..1, (g n x - (hE : ℝ → ℝ) x) ^ 2 := fun n => by
    have e : u n - hE = ((hmem n).sub hmh).toLp (g n - (hE : ℝ → ℝ)) := by
      rw [hu]
      conv_lhs => rw [← eh]
      exact (MemLp.toLp_sub (hmem n) hmh).symm
    rw [← real_inner_self_eq_norm_sq, e, inner_toLp, int_self]
    rfl
  refine ⟨(hE : ℝ → ℝ), (Lp.stronglyMeasurable hE).measurable,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hmh.integrable one_le_two),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable hE)).1 hmh), fun ε hε => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    rw [Real.sq_sqrt hε.le, hnorm2] at h2
    exact h2
  · obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    refine ⟨ns, hns, ?_⟩
    have hall : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ n, (u n : ℝ → ℝ) x = g n x :=
      ae_all_iff.2 fun n => by rw [hu]; exact (hmem n).coeFn_toLp
    filter_upwards [hae, hall] with x hx hall
    have e : (fun n => g (ns n) x) = fun n => (u (ns n) : ℝ → ℝ) x :=
      funext fun n => (hall (ns n)).symm
    rw [e]; exact hx

/-- `∫w² ≤ (1+η)∫w_n² + (1+1/η)∫(w - w_n)²` -/
lemma int_sq_eta2 {w wn : ℝ → ℝ} {η : ℝ}
    (hw2 : IntervalIntegrable (fun x => w x ^ 2) volume 0 1)
    (hwn2 : IntervalIntegrable (fun x => wn x ^ 2) volume 0 1)
    (hd2 : IntervalIntegrable (fun x => (w x - wn x) ^ 2) volume 0 1) (hη : 0 < η) :
    ∫ x in (0:ℝ)..1, w x ^ 2 ≤ (1 + η) * (∫ x in (0:ℝ)..1, wn x ^ 2) +
      (1 + 1 / η) * ∫ x in (0:ℝ)..1, (w x - wn x) ^ 2 := by
  have i1 : IntervalIntegrable (fun x => (1 + η) * wn x ^ 2) volume 0 1 := hwn2.const_mul _
  have i2 : IntervalIntegrable (fun x => (1 + 1 / η) * (w x - wn x) ^ 2) volume 0 1 :=
    hd2.const_mul _
  have h := intervalIntegral.integral_mono_on zero_le_one hw2 (i1.add i2) fun x _ => by
    show w x ^ 2 ≤ (1 + η) * wn x ^ 2 + (1 + 1 / η) * (w x - wn x) ^ 2
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = wn x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = w x - wn x := ⟨_, rfl⟩
    have hw : w x = a + b := by rw [ha, hb]; ring
    rw [← hb, ← ha, hw]
    have key : 2 * a * b ≤ η * a ^ 2 + b ^ 2 / η := by
      have e : η * a ^ 2 + b ^ 2 / η - 2 * a * b = (η * a - b) ^ 2 / η := by
        field_simp; ring
      have : 0 ≤ (η * a - b) ^ 2 / η := by positivity
      linarith
    calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
      _ ≤ a ^ 2 + (η * a ^ 2 + b ^ 2 / η) + b ^ 2 := by linarith
      _ = (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by ring
  rwa [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h

/-- integrals over subintervals are close when the functions are close in `L²` -/
lemma int_close {f h : ℝ → ℝ} {ε : ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hh : IntervalIntegrable h volume 0 1)
    (hd2 : IntervalIntegrable (fun x => (f x - h x) ^ 2) volume 0 1)
    (hb : ∫ x in (0:ℝ)..1, (f x - h x) ^ 2 ≤ ε ^ 2) (hε : 0 ≤ ε) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    |(∫ t in x..y, f t) - ∫ t in x..y, h t| ≤ ε := by
  have sub : uIcc x y ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 hy.2
  have hd : IntervalIntegrable (fun t => f t - h t) volume 0 1 := hf.sub hh
  rw [← intervalIntegral.integral_sub (hf.mono_set sub) (hh.mono_set sub)]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := fun t => f t - h t)
    (μ := volume) hxy
  have h2 := intervalIntegral.integral_mono_interval (f := fun t => |f t - h t|) (μ := volume)
    hx.1 hxy hy.2 (Filter.Eventually.of_forall fun t => abs_nonneg _) hd.abs
  have h3 := L1_le_L2 hd hd2
  have h4 := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq hε] at h4
  linarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.L2_cauchy_limit
