import Mathlib

/-! # A uniformly convergent subsequence (Arzelà–Ascoli on `[0,1]`)

A sequence of continuous functions, uniformly bounded and uniformly Hölder on `[0,1]`, has a
subsequence converging uniformly on `[0,1]`; the limit is given as a continuous function on
`ℝ`, constant on `(-∞,0]` and on `[1,∞)`. -/

open Set Filter Topology BoundedContinuousFunction

namespace PaperVerify.IM2

theorem unif_subseq {f : ℕ → ℝ → ℝ} {Cb C α : ℝ} (hα : 0 < α) (hc : ∀ n, Continuous (f n))
    (hb : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |f n x| ≤ Cb)
    (hh : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f n x - f n y| ≤ C * |x - y| ^ α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ → ℝ, Continuous F ∧ (∀ x, x ≤ 0 → F x = F 0) ∧
      (∀ x, 1 ≤ x → F x = F 1) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |f (φ n) x - F x| ≤ ε := by
  let u : ℕ → (Icc (0:ℝ) 1 →ᵇ ℝ) := fun n =>
    mkOfCompact ⟨fun x : Icc (0:ℝ) 1 => f n x, (hc n).comp continuous_subtype_val⟩
  have hu : ∀ n (x : Icc (0:ℝ) 1), u n x = f n x := fun n x => rfl
  have blim : Tendsto (fun t : ℝ => C * t ^ α) (𝓝 0) (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const hα.le).tendsto (0:ℝ)
    rw [Real.zero_rpow hα.ne'] at h1
    simpa using h1.const_mul C
  have heq : Equicontinuous ((↑) : range u → Icc (0:ℝ) 1 → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t => C * t ^ α) blim _ ?_
    rintro x y ⟨g, n, rfl⟩
    show dist (u n x) (u n y) ≤ C * dist x y ^ α
    rw [hu, hu, Real.dist_eq]
    exact hh n x x.2 y y.2
  have hcpt := arzela_ascoli (Icc (-Cb) Cb) isCompact_Icc (range u)
    (by
      rintro g x ⟨n, rfl⟩
      rw [hu]
      exact abs_le.1 (hb n x x.2)) heq
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := u)
    (fun n => subset_closure (mem_range_self n))
  refine ⟨φ, hφ, fun x => a (projIcc 0 1 zero_le_one x),
    a.continuous.comp continuous_projIcc, fun x hx => ?_, fun x hx => ?_, fun ε hε => ?_⟩
  · show a (projIcc 0 1 zero_le_one x) = a (projIcc 0 1 zero_le_one 0)
    rw [projIcc_of_le_left _ hx, projIcc_of_le_left _ le_rfl]
  · show a (projIcc 0 1 zero_le_one x) = a (projIcc 0 1 zero_le_one 1)
    rw [projIcc_of_right_le _ hx, projIcc_of_right_le _ le_rfl]
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    have h1 := hN n hn
    have h2 := dist_coe_le_dist (f := u (φ n)) (g := a) ⟨x, hx⟩
    show |f (φ n) x - a (projIcc 0 1 zero_le_one x)| ≤ ε
    rw [projIcc_of_mem _ hx]
    rw [Real.dist_eq] at h2
    exact (h2.trans h1.le)

end PaperVerify.IM2

#print axioms PaperVerify.IM2.unif_subseq
