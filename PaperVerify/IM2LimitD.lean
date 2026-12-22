import PaperVerify.IM2LimitC

/-! # compactness of the class `Z` (`s = 3 + σ`), part D

`Z_compact_Hs`: every sequence in `Z` has a subsequence converging uniformly on `[0,1]` to an
element of `Z`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma tendsto_of_unif {u : ℕ → ℝ} {a : ℝ} (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - a| ≤ ε) :
    Tendsto u atTop (𝓝 a) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; linarith [hN n hn]⟩

theorem limit_dist {σ μ R : ℝ} (r : RefS σ) (M : ℕ → MedHs σ) (hZ : ∀ n, (M n).InZHs μ r R)
    (Minf : MedHs σ)
    (hl : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).q x - Minf.q x| ≤ ε ∧ |(M n).q1 x - Minf.q1 x| ≤ ε ∧
        |(M n).q2 x - Minf.q2 x| ≤ ε ∧ |(M n).q3 x - Minf.q3 x| ≤ ε) :
    Minf.dist2 r ≤ R ^ 2 := by
  have hlimpt : ∀ x ∈ Ioc (0:ℝ) 1, Tendsto (fun n => (M n).q3 x - r.r3 x) atTop
      (𝓝 (Minf.q3 x - r.r3 x)) := fun x hx => tendsto_of_unif fun ε hε => by
    obtain ⟨N, hN⟩ := hl ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := (hN n hn x (Ioc_subset_Icc_self hx)).2.2.2
    rwa [show (M n).q3 x - r.r3 x - (Minf.q3 x - r.r3 x) = (M n).q3 x - Minf.q3 x by ring]
  have hlsc := Sem_lsc (σ := σ) (g := fun n x => (M n).q3 x - r.r3 x)
    (G := fun x => Minf.q3 x - r.r3 x) (fun n => (M n).c3.sub r.c3) hlimpt
  have Sfin : ∀ n, Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1 ≠ ⊤ := fun n => sem_sub_fin (M n) r
  have dn : ∀ n, (∫ x in (0:ℝ)..1, ((M n).q x - r.r0 x) ^ 2) +
      (∫ x in (0:ℝ)..1, ((M n).q1 x - r.r1 x) ^ 2) + (∫ x in (0:ℝ)..1, ((M n).q2 x - r.r2 x) ^ 2) +
      (∫ x in (0:ℝ)..1, ((M n).q3 x - r.r3 x) ^ 2) +
      (Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1).toReal ≤ R ^ 2 := fun n => by
    have := (hZ n).dist
    unfold MedHs.dist2 Hsq at this
    exact this
  have SnR : ∀ n, (Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1).toReal ≤ R ^ 2 := fun n => by
    have := dn n
    linarith [int_sq_nonneg (fun x => (M n).q x - r.r0 x),
      int_sq_nonneg (fun x => (M n).q1 x - r.r1 x), int_sq_nonneg (fun x => (M n).q2 x - r.r2 x),
      int_sq_nonneg (fun x => (M n).q3 x - r.r3 x)]
  have hSnR : ∀ n, Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1 ≤ ENNReal.ofReal (R ^ 2) := fun n => by
    rw [← ENNReal.ofReal_toReal (Sfin n)]
    exact ENNReal.ofReal_le_ofReal (SnR n)
  have hfin : Sem σ (fun x => Minf.q3 x - r.r3 x) 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hlsc.trans (liminf_le_of_frequently_le' (Frequently.of_forall hSnR)))
  have hS : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, (Sem σ (fun x => Minf.q3 x - r.r3 x) 0 1).toReal ≤
      (Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1).toReal + ε := fun ε hε => by
    by_cases h : (Sem σ (fun x => Minf.q3 x - r.r3 x) 0 1).toReal ≤ ε
    · exact ⟨0, fun n _ => by
        have : 0 ≤ (Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1).toReal := ENNReal.toReal_nonneg
        linarith⟩
    · push_neg at h
      have h1 : ENNReal.ofReal ((Sem σ (fun x => Minf.q3 x - r.r3 x) 0 1).toReal - ε) <
          Sem σ (fun x => Minf.q3 x - r.r3 x) 0 1 :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfin).2 (by linarith)
      have h2 := eventually_lt_of_lt_liminf (lt_of_lt_of_le h1 hlsc)
      obtain ⟨N, hN⟩ := eventually_atTop.1 h2
      refine ⟨N, fun n hn => ?_⟩
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (Sfin n)).1 (hN n hn)
      linarith
  obtain ⟨a0, a1, a2, a3⟩ := Minf.cont
  unfold MedHs.dist2 Hsq
  refine eta_eps_le (sq_nonneg R) fun η hη ε hε => ?_
  obtain ⟨N1, hN1⟩ := hl ε hε
  obtain ⟨N2, hN2⟩ := hS ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max N1 N2 := ⟨_, rfl⟩
  have b := hN1 n (by rw [hn]; exact le_max_left _ _)
  have s := hN2 n (by rw [hn]; exact le_max_right _ _)
  obtain ⟨m0, m1, m2, m3⟩ := (M n).cont
  have t0 := int_sq_eta (w := fun x => Minf.q x - r.r0 x) (wn := fun x => (M n).q x - r.r0 x)
    (a0.sub r.c0) (m0.sub r.c0) (fun x hx => by
      rw [show Minf.q x - r.r0 x - ((M n).q x - r.r0 x) = -((M n).q x - Minf.q x) by ring,
        abs_neg]; exact (b x hx).1) hη
  have t1 := int_sq_eta (w := fun x => Minf.q1 x - r.r1 x) (wn := fun x => (M n).q1 x - r.r1 x)
    (a1.sub r.c1) (m1.sub r.c1) (fun x hx => by
      rw [show Minf.q1 x - r.r1 x - ((M n).q1 x - r.r1 x) = -((M n).q1 x - Minf.q1 x) by ring,
        abs_neg]; exact (b x hx).2.1) hη
  have t2 := int_sq_eta (w := fun x => Minf.q2 x - r.r2 x) (wn := fun x => (M n).q2 x - r.r2 x)
    (a2.sub r.c2) (m2.sub r.c2) (fun x hx => by
      rw [show Minf.q2 x - r.r2 x - ((M n).q2 x - r.r2 x) = -((M n).q2 x - Minf.q2 x) by ring,
        abs_neg]; exact (b x hx).2.2.1) hη
  have t3 := int_sq_eta (w := fun x => Minf.q3 x - r.r3 x) (wn := fun x => (M n).q3 x - r.r3 x)
    (a3.sub r.c3.continuousOn) (m3.sub r.c3.continuousOn) (fun x hx => by
      rw [show Minf.q3 x - r.r3 x - ((M n).q3 x - r.r3 x) = -((M n).q3 x - Minf.q3 x) by ring,
        abs_neg]; exact (b x hx).2.2.2) hη
  have hSn0 : 0 ≤ (Sem σ (fun x => (M n).q3 x - r.r3 x) 0 1).toReal := ENNReal.toReal_nonneg
  have p1 := mul_nonneg hη.le hSn0
  have p2 := mul_le_mul_of_nonneg_left (dn n) (by linarith : 0 ≤ 1 + η)
  linarith

theorem Z_compact_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefS σ) (M : ℕ → MedHs σ)
    (hZ : ∀ n, (M n).InZHs μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Minf : MedHs σ, Minf.InZHs μ r R ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |(M (φ n)).q x - Minf.q x| ≤ ε := by
  obtain ⟨φ, hφ, F0, F1, F2, F3, ⟨c0, c1, c2, c3⟩, e1, e1', hl⟩ := limit_fun hσ r M hZ
  have hfin : Sem σ F3 0 1 ≠ ⊤ := by
    have hlsc := Sem_lsc (σ := σ) (g := fun n => (M (φ n)).q3) (G := F3) (fun n => (M (φ n)).c3)
      (fun x hx => tendsto_of_unif fun ε hε => by
        obtain ⟨N, hN⟩ := hl ε hε
        exact ⟨N, fun n hn => (hN n hn x (Ioc_subset_Icc_self hx)).2.2.2⟩)
    have hb : ∀ n, Sem σ (M (φ n)).q3 0 1 ≤ ENNReal.ofReal (2 * R ^ 2 + 2 * r.nsq) := fun n => by
      rw [← ENNReal.ofReal_toReal (M (φ n)).fin]
      exact ENNReal.ofReal_le_ofReal (sem_q3_le (hZ (φ n)))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hlsc.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb)))
  obtain ⟨Minf, hq0, hq1, hq2, hq3, lb⟩ := limit_med r (fun n => M (φ n)) (fun n => hZ (φ n))
    c0 c1 c2 c3 e1 e1' hl hfin
  have hl' : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M (φ n)).q x - Minf.q x| ≤ ε ∧ |(M (φ n)).q1 x - Minf.q1 x| ≤ ε ∧
        |(M (φ n)).q2 x - Minf.q2 x| ≤ ε ∧ |(M (φ n)).q3 x - Minf.q3 x| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hl ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [hq0 x hx, hq1, hq2, hq3]
    exact hN n hn x hx
  refine ⟨φ, hφ, Minf, ⟨(hZ 0).hμ, lb, limit_dist r (fun n => M (φ n)) (fun n => hZ (φ n)) Minf hl'⟩,
    fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl' ε hε
  exact ⟨N, fun n hn x hx => (hN n hn x hx).1⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.Z_compact_Hs
