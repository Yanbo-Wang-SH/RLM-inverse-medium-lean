import PaperVerify.IM2Compact

/-! # weak sequential compactness in `L²(0,1)`

A sequence bounded in `L²(0,1)` has a subsequence whose integrals over all subintervals converge
to those of an `L²` function `h`, and `∫h² ≤ ∫g_n² + ε` eventually (sequential Banach–Alaoglu in
the separable Hilbert space `L²` and the Riesz representation). -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

/-- weak sequential compactness of bounded sets in a separable Hilbert space -/
theorem hilbert_weak_subseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (u : ℕ → E) {R : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : E, ∀ v : E,
      Tendsto (fun n => inner ℝ (u (φ n)) v) atTop (𝓝 (inner ℝ h v)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → WeakDual ℝ E,
      ∀ n, w n = StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n)) :=
    ⟨fun n => _, fun n => rfl⟩
  have hmem : ∀ n, w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R :=
    fun n => by
      show WeakDual.toStrongDual (w n) ∈ Metric.closedBall (0 : StrongDual ℝ E) R
      rw [mem_closedBall_zero_iff, hw]
      show ‖InnerProductSpace.toDual ℝ E (u n)‖ ≤ R
      rw [LinearIsometryEquiv.norm_map]; exact hu n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 R) hmem
  refine ⟨φ, hφ, (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual a), fun v => ?_⟩
  have h1 := (WeakDual.tendsto_iff_forall_eval_tendsto.1 hlim) v
  have e : inner ℝ ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual a)) v = a v := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [e]
  have e2 : ∀ n, (w ∘ φ) n v = inner ℝ (u (φ n)) v := fun n => by
    show w (φ n) v = _
    rw [hw]; rfl
  simpa only [e2] using h1

/-- weak lower semicontinuity of the norm -/
lemma weak_norm_lsc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℕ → E}
    {h : E} (hw : ∀ v : E, Tendsto (fun n => inner ℝ (u n) v) atTop (𝓝 (inner ℝ h v))) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ‖h‖ ^ 2 ≤ ‖u n‖ ^ 2 + ε := by
  have h1 := hw h
  rw [real_inner_self_eq_norm_sq] at h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq] at h2
  have h3 := (abs_lt.1 h2).1
  have h4 : 0 ≤ ‖u n - h‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h4
  linarith

local notation "μ01" => (volume.restrict (Ioc (0:ℝ) 1) : Measure ℝ)

lemma inner_toLp {f k : ℝ → ℝ} (hf : MemLp f 2 μ01) (hk : MemLp k 2 μ01) :
    inner ℝ (hf.toLp f) (hk.toLp k) = ∫ a, f a * k a ∂μ01 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with a h1 h2
  rw [h1, h2]
  simp [mul_comm]

lemma int_test {f : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∫ a, f a * (Ioc x y).indicator (fun _ => (1:ℝ)) a ∂μ01 = ∫ t in x..y, f t := by
  have e : (fun a => f a * (Ioc x y).indicator (fun _ => (1:ℝ)) a) = (Ioc x y).indicator f := by
    funext a
    by_cases h : a ∈ Ioc x y <;> simp [h]
  rw [e, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc hx hy), intervalIntegral.integral_of_le hxy]

lemma int_self {f : ℝ → ℝ} : ∫ a, f a * f a ∂μ01 = ∫ x in (0:ℝ)..1, f x ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (Eventually.of_forall fun a => by show f a * f a = f a ^ 2; ring)

theorem L2_weak_limit {g : ℕ → ℝ → ℝ} {R2 : ℝ}
    (hi : ∀ n, IntervalIntegrable (g n) volume 0 1)
    (hi2 : ∀ n, IntervalIntegrable (fun x => g n x ^ 2) volume 0 1)
    (hb : ∀ n, ∫ x in (0:ℝ)..1, g n x ^ 2 ≤ R2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → ℝ, IntervalIntegrable h volume 0 1 ∧
      IntervalIntegrable (fun x => h x ^ 2) volume 0 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
        Tendsto (fun n => ∫ t in x..y, g (φ n) t) atTop (𝓝 (∫ t in x..y, h t))) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∫ x in (0:ℝ)..1, h x ^ 2 ≤ (∫ x in (0:ℝ)..1, g (φ n) x ^ 2) + ε := by
  haveI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : IsFiniteMeasure μ01 :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Ioc_lt_top⟩
  have hmem : ∀ n, MemLp (g n) 2 μ01 := fun n =>
    (memLp_two_iff_integrable_sq (hi n).1.aestronglyMeasurable).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hi2 n))
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Lp ℝ 2 μ01, ∀ n, u n = (hmem n).toLp (g n) :=
    ⟨fun n => _, fun n => rfl⟩
  have hnorm : ∀ n, ‖u n‖ ^ 2 = ∫ x in (0:ℝ)..1, g n x ^ 2 := fun n => by
    rw [← real_inner_self_eq_norm_sq, hu, inner_toLp, int_self]
  have hR0 : 0 ≤ R2 := (sq_nonneg _).trans ((hnorm 0).le.trans (hb 0))
  have hub : ∀ n, ‖u n‖ ≤ Real.sqrt R2 := fun n => by
    have h1 := Real.sqrt_le_sqrt ((hnorm n).le.trans (hb n))
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  obtain ⟨φ, hφ, hE, hw⟩ := hilbert_weak_subseq u hub
  have hmh : MemLp (hE : ℝ → ℝ) 2 μ01 := Lp.memLp hE
  have eh : hmh.toLp (hE : ℝ → ℝ) = hE := Lp.toLp_coeFn hE hmh
  have hnh : ‖hE‖ ^ 2 = ∫ x in (0:ℝ)..1, (hE : ℝ → ℝ) x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← eh]
    rw [inner_toLp, int_self]
  refine ⟨φ, hφ, (hE : ℝ → ℝ),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hmh.integrable one_le_two),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable hE)).1 hmh), fun x hx y hy hxy => ?_,
    fun ε hε => ?_⟩
  · have hk : MemLp ((Ioc x y).indicator (fun _ => (1:ℝ))) 2 μ01 :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1:ℝ) (Or.inr (measure_ne_top _ _))
    have h1 := hw (hk.toLp _)
    have e1 : ∀ n, inner ℝ (u (φ n)) (hk.toLp _) = ∫ t in x..y, g (φ n) t := fun n => by
      rw [hu, inner_toLp, int_test hx.1 hxy hy.2]
    have e2 : inner ℝ hE (hk.toLp _) = ∫ t in x..y, (hE : ℝ → ℝ) t := by
      conv_lhs => rw [← eh]
      rw [inner_toLp, int_test hx.1 hxy hy.2]
    simpa only [e1, e2] using h1
  · obtain ⟨N, hN⟩ := weak_norm_lsc (u := fun n => u (φ n)) hw hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [hnh] at this
    rw [← hnorm (φ n)]
    exact this

end PaperVerify.IM2

#print axioms PaperVerify.IM2.L2_weak_limit
