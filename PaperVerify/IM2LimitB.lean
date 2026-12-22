import PaperVerify.IM2LimitA

/-! # compactness of the class `Z` (`s = 3 + σ`), part B

The uniform limits `F₀, …, F₃` of `q, q', q'', q'''` form a medium: the derivative relations
pass to the limit through the fundamental theorem of calculus. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

theorem limit_med {σ μ R : ℝ} (r : RefS σ) (M : ℕ → MedHs σ) (hZ : ∀ n, (M n).InZHs μ r R)
    {F0 F1 F2 F3 : ℝ → ℝ} (c0 : Continuous F0) (c1 : Continuous F1) (c2 : Continuous F2)
    (c3 : Continuous F3) (e1 : ∀ x, x ≤ 0 → F1 x = F1 0) (e1' : ∀ x, 1 ≤ x → F1 x = F1 1)
    (hl : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).q x - F0 x| ≤ ε ∧ |(M n).q1 x - F1 x| ≤ ε ∧ |(M n).q2 x - F2 x| ≤ ε ∧
        |(M n).q3 x - F3 x| ≤ ε)
    (hfin : Sem σ F3 0 1 ≠ ⊤) :
    ∃ Minf : MedHs σ, (∀ x ∈ Icc (0:ℝ) 1, Minf.q x = F0 x) ∧ Minf.q1 = F1 ∧ Minf.q2 = F2 ∧
      Minf.q3 = F3 ∧ ∀ x, μ ≤ 1 + Minf.q x := by
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have one : ∀ ε > 0, ∃ n : ℕ, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).q x - F0 x| ≤ ε ∧ |(M n).q1 x - F1 x| ≤ ε ∧ |(M n).q2 x - F2 x| ≤ ε ∧
        |(M n).q3 x - F3 x| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hl ε hε
    exact ⟨N, hN N le_rfl⟩
  have q0 : ∀ n, (M n).q 0 = 0 := fun n => (M n).h0 0 (fun h => lt_irrefl _ h.1)
  have q1' : ∀ n, (M n).q 1 = 0 := fun n => (M n).h0 1 (fun h => lt_irrefl _ h.2)
  have F10 : F1 0 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := (hn 0 z0).2.1
    rw [(q1_ends (M n).toMed).1] at this
    rwa [abs_sub_comm] at this
  have F11 : F1 1 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := (hn 1 z1).2.1
    rw [(q1_ends (M n).toMed).2] at this
    rwa [abs_sub_comm] at this
  have F01 : F0 1 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := (hn 1 z1).1
    rw [q1' n] at this
    rwa [abs_sub_comm] at this
  have L0 : ∀ x ∈ Icc (0:ℝ) 1, F0 x = ∫ t in (0:ℝ)..x, F1 t := fun x hx =>
    eq_of_approx fun ε hε => by
      obtain ⟨n, hn⟩ := one (ε / 2) (by positivity)
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x)
        (fun t _ => (M n).hd t) ((M n).hc1.intervalIntegrable 0 x)
      rw [q0 n, sub_zero] at ftc
      have i := int_approx (g := (M n).q1) (G := F1) (M n).hc1.continuousOn c1.continuousOn hx
        (fun t ht => (hn t ht).2.1)
      rw [ftc] at i
      have a := (hn x hx).1
      have := abs_sub_le (F0 x) ((M n).q x) (∫ t in (0:ℝ)..x, F1 t)
      rw [abs_sub_comm (F0 x) ((M n).q x)] at this
      linarith
  have L2 : ∀ x ∈ Icc (0:ℝ) 1, F1 x = ∫ t in (0:ℝ)..x, F2 t := fun x hx =>
    eq_of_approx fun ε hε => by
      obtain ⟨n, hn⟩ := one (ε / 2) (by positivity)
      have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        ((M n).hc1.continuousOn.mono hsub)
        (fun t ht => (M n).hd2 t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
        (((M n).hc2.mono hsub).intervalIntegrable_of_Icc hx.1)
      rw [(q1_ends (M n).toMed).1, sub_zero] at ftc
      have i := int_approx (g := (M n).q2) (G := F2) (M n).hc2 c2.continuousOn hx
        (fun t ht => (hn t ht).2.2.1)
      rw [ftc] at i
      have a := (hn x hx).2.1
      have := abs_sub_le (F1 x) ((M n).q1 x) (∫ t in (0:ℝ)..x, F2 t)
      rw [abs_sub_comm (F1 x) ((M n).q1 x)] at this
      linarith
  have L3 : ∀ x ∈ Icc (0:ℝ) 1, F2 x = F2 0 + ∫ t in (0:ℝ)..x, F3 t := fun x hx =>
    eq_of_approx fun ε hε => by
      obtain ⟨n, hn⟩ := one (ε / 3) (by positivity)
      have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        ((M n).hc2.mono hsub)
        (fun t ht => (M n).hd3 t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
        (((M n).hc3.mono hsub).intervalIntegrable_of_Icc hx.1)
      have i := int_approx (g := (M n).q3) (G := F3) (M n).hc3 c3.continuousOn hx
        (fun t ht => (hn t ht).2.2.2)
      rw [ftc] at i
      have a := abs_le.1 (hn x hx).2.2.1
      have b := abs_le.1 (hn 0 z0).2.2.1
      have c := abs_le.1 i
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  -- the limit medium
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ → ℝ, G0 = fun x => ∫ t in (0:ℝ)..x, F1 t := ⟨_, rfl⟩
  have dG0 : ∀ x, HasDerivAt G0 (F1 x) x := fun x => by
    rw [hG0]; exact (c1.integral_hasStrictDerivAt 0 x).hasDerivAt
  have GF : ∀ x ∈ Icc (0:ℝ) 1, G0 x = F0 x := fun x hx => by
    rw [hG0]; exact (L0 x hx).symm
  have Gneg : ∀ x, x ≤ 0 → G0 x = 0 := fun x hx => by
    rw [hG0]
    show ∫ t in (0:ℝ)..x, F1 t = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
      rw [uIcc_of_ge hx] at ht
      show F1 t = 0
      rw [e1 t ht.2, F10])]
    exact intervalIntegral.integral_zero
  have Gpos : ∀ x, 1 ≤ x → G0 x = 0 := fun x hx => by
    rw [hG0]
    show ∫ t in (0:ℝ)..x, F1 t = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable 0 1)
      (c1.intervalIntegrable 1 x), ← L0 1 z1, F01, zero_add,
      intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
        rw [uIcc_of_le hx] at ht
        show F1 t = 0
        rw [e1' t ht.1, F11])]
    exact intervalIntegral.integral_zero
  have Gz : ∀ t, t ∉ Ioo (0:ℝ) 1 → G0 t = 0 := fun t ht => by
    by_cases h : t ≤ 0
    · exact Gneg t h
    · exact Gpos t (by
        by_contra h1
        exact ht ⟨not_le.1 h, not_le.1 h1⟩)
  have hμ1 : μ ≤ 1 := by
    have := (hZ 0).lb 0
    rw [q0 0] at this; linarith
  have lb : ∀ x, μ ≤ 1 + G0 x := fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [GF x hx]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := one ε hε
      have a := (abs_le.1 (hn x hx).1).2
      have := (hZ n).lb x
      linarith
    · rw [Gz x (fun h => hx (Ioo_subset_Icc_self h))]; linarith
  have d2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F1 (F2 x) x := fun x hx => by
    have ev : F1 =ᶠ[𝓝 x] fun y => ∫ t in (0:ℝ)..y, F2 t := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact L2 y (Ioo_subset_Icc_self hy)
    exact ((c2.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_of_eventuallyEq ev
  have d3 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F2 (F3 x) x := fun x hx => by
    have ev : F2 =ᶠ[𝓝 x] fun y => F2 0 + ∫ t in (0:ℝ)..y, F3 t := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact L3 y (Ioo_subset_Icc_self hy)
    exact (((c3.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (F2 0)).congr_of_eventuallyEq
      ev
  refine ⟨{ q := G0, q1 := F1, q2 := F2, q3 := F3, μ0 := μ, hμ0 := (hZ 0).hμ, hd := dG0,
            hc1 := c1, h0 := Gz, hμ := lb, hd2 := d2, hd3 := d3, hc2 := c2.continuousOn,
            hc3 := c3.continuousOn, hm2 := c2.measurable, c3 := c3, fin := hfin },
    GF, rfl, rfl, rfl, lb⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.limit_med
