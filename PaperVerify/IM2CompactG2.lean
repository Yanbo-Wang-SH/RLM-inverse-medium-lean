import PaperVerify.IM2CompactG1

/-! # compactness of the class `Z` for `s = p + 4 + σ`, `1/2 < σ`, part 2

The uniform limit of the tower levels is again a medium of the class. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

/-- one index for all levels -/
lemma unif_all {m : ℕ} {u : ℕ → ℕ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hl : ∀ j ≤ m, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |u j n x - F j x| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≤ m, ∀ x ∈ Icc (0:ℝ) 1, |u j n x - F j x| ≤ ε := by
  have h : ∀ j, ∃ N : ℕ, j ≤ m → ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |u j n x - F j x| ≤ ε := fun j => by
    by_cases hj : j ≤ m
    · obtain ⟨N, hN⟩ := hl j hj ε hε
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Nf hNf using h
  refine ⟨(Finset.range (m + 1)).sup Nf, fun n hn j hj x hx => ?_⟩
  have h1 : Nf j ≤ (Finset.range (m + 1)).sup Nf :=
    Finset.le_sup (f := Nf) (Finset.mem_range.2 (by omega))
  exact hNf j hj n (h1.trans hn) x hx

theorem limit_med_G {p : ℕ} {σ μ R : ℝ} (r : RefG p σ) (M : ℕ → MedG p σ)
    (hZ : ∀ n, (M n).InZG μ r R) {F : ℕ → ℝ → ℝ}
    (hF : ∀ j ≤ p + 4, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
      (∀ x, 1 ≤ x → F j x = F j 1))
    (hl : ∀ j ≤ p + 4, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - F j x| ≤ ε)
    (hfin : Sem σ (F (p + 4)) 0 1 ≠ ⊤) :
    ∃ Minf : MedG p σ, (∀ j ≤ p + 4, ∀ x ∈ Icc (0:ℝ) 1, Minf.T.D j x = F j x) ∧
      Minf.T.D (p + 4) = F (p + 4) ∧ ∀ x, μ ≤ 1 + Minf.q x := by
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have one : ∀ ε > 0, ∃ n : ℕ, ∀ j ≤ p + 4, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - F j x| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := unif_all (u := fun j n => (M n).T.D j) hl hε
    exact ⟨N, hN N le_rfl⟩
  have D00 : ∀ n, (M n).T.D 0 0 = 0 := fun n => by
    rw [(M n).e0]; exact (M n).h0 0 (fun h => lt_irrefl _ h.1)
  have D01 : ∀ n, (M n).T.D 0 1 = 0 := fun n => by
    rw [(M n).e0]; exact (M n).h0 1 (fun h => lt_irrefl _ h.2)
  have D10 : ∀ n, (M n).T.D 1 0 = 0 := fun n => by
    rw [(M n).e1]; exact (q1_ends (M n).toMed).1
  have D11 : ∀ n, (M n).T.D 1 1 = 0 := fun n => by
    rw [(M n).e1]; exact (q1_ends (M n).toMed).2
  have F00 : F 0 0 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := hn 0 (by omega) 0 z0
    rw [D00 n] at this
    rwa [abs_sub_comm] at this
  have F01 : F 0 1 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := hn 0 (by omega) 1 z1
    rw [D01 n] at this
    rwa [abs_sub_comm] at this
  have F10 : F 1 0 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := hn 1 (by omega) 0 z0
    rw [D10 n] at this
    rwa [abs_sub_comm] at this
  have F11 : F 1 1 = 0 := eq_of_approx fun ε hε => by
    obtain ⟨n, hn⟩ := one ε hε
    have := hn 1 (by omega) 1 z1
    rw [D11 n] at this
    rwa [abs_sub_comm] at this
  have L : ∀ j < p + 4, ∀ x ∈ Icc (0:ℝ) 1,
      F j x = F j 0 + ∫ t in (0:ℝ)..x, F (j + 1) t := fun j hj x hx =>
    eq_of_approx fun ε hε => by
      obtain ⟨n, hn⟩ := one (ε / 3) (by positivity)
      have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (((M n).T.cD j hj.le).mono hsub)
        (fun t ht => (M n).T.dD j hj t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
        ((((M n).T.cD (j + 1) (by omega)).mono hsub).intervalIntegrable_of_Icc hx.1)
      have i := int_approx (g := (M n).T.D (j + 1)) (G := F (j + 1))
        ((M n).T.cD (j + 1) (by omega)) (hF (j + 1) (by omega)).1.continuousOn hx
        (fun t ht => hn (j + 1) (by omega) t ht)
      rw [ftc] at i
      have a := abs_le.1 (hn j hj.le x hx)
      have b := abs_le.1 (hn j hj.le 0 z0)
      have c := abs_le.1 i
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have c1 : Continuous (F 1) := (hF 1 (by omega)).1
  have c2 : Continuous (F 2) := (hF 2 (by omega)).1
  have c3 : Continuous (F 3) := (hF 3 (by omega)).1
  have e1 : ∀ x, x ≤ 0 → F 1 x = F 1 0 := (hF 1 (by omega)).2.1
  have e1' : ∀ x, 1 ≤ x → F 1 x = F 1 1 := (hF 1 (by omega)).2.2
  have L0 : ∀ x ∈ Icc (0:ℝ) 1, F 0 x = ∫ t in (0:ℝ)..x, F 1 t := fun x hx => by
    have h := L 0 (by omega) x hx
    rw [F00, zero_add] at h
    exact h
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ → ℝ, G0 = fun x => ∫ t in (0:ℝ)..x, F 1 t := ⟨_, rfl⟩
  have dG0 : ∀ x, HasDerivAt G0 (F 1 x) x := fun x => by
    rw [hG0]; exact (c1.integral_hasStrictDerivAt 0 x).hasDerivAt
  have cG0 : Continuous G0 := continuous_iff_continuousAt.2 fun x => (dG0 x).continuousAt
  have GF : ∀ x ∈ Icc (0:ℝ) 1, G0 x = F 0 x := fun x hx => by
    rw [hG0]; exact (L0 x hx).symm
  have Gneg : ∀ x, x ≤ 0 → G0 x = 0 := fun x hx => by
    rw [hG0]
    show ∫ t in (0:ℝ)..x, F 1 t = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
      rw [uIcc_of_ge hx] at ht
      show F 1 t = 0
      rw [e1 t ht.2, F10])]
    exact intervalIntegral.integral_zero
  have Gpos : ∀ x, 1 ≤ x → G0 x = 0 := fun x hx => by
    rw [hG0]
    show ∫ t in (0:ℝ)..x, F 1 t = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable 0 1)
      (c1.intervalIntegrable 1 x), ← L0 1 z1, F01, zero_add,
      intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
        rw [uIcc_of_le hx] at ht
        show F 1 t = 0
        rw [e1' t ht.1, F11])]
    exact intervalIntegral.integral_zero
  have Gz : ∀ t, t ∉ Ioo (0:ℝ) 1 → G0 t = 0 := fun t ht => by
    by_cases h : t ≤ 0
    · exact Gneg t h
    · exact Gpos t (by
        by_contra h1
        exact ht ⟨not_le.1 h, not_le.1 h1⟩)
  have q0 : ∀ n, (M n).q 0 = 0 := fun n => (M n).h0 0 (fun h => lt_irrefl _ h.1)
  have hμ1 : μ ≤ 1 := by
    have := (hZ 0).lb 0
    rw [q0 0] at this; linarith
  have lb : ∀ x, μ ≤ 1 + G0 x := fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [GF x hx]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := one ε hε
      have a := (abs_le.1 (hn 0 (by omega) x hx)).2
      have e : (M n).T.D 0 x = (M n).q x := congrFun (M n).e0 x
      rw [e] at a
      have := (hZ n).lb x
      linarith
    · rw [Gz x (fun h => hx (Ioo_subset_Icc_self h))]; linarith
  have dF : ∀ j, j < p + 4 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (F j) (F (j + 1) x) x :=
    fun j hj x hx => by
      have ev : F j =ᶠ[𝓝 x] fun y => F j 0 + ∫ t in (0:ℝ)..y, F (j + 1) t := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact L j hj y (Ioo_subset_Icc_self hy)
      exact ((((hF (j + 1) (by omega)).1.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add
        (F j 0)).congr_of_eventuallyEq ev
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ → ℝ, D = fun j => if j = 0 then G0 else F j := ⟨_, rfl⟩
  have D0 : D 0 = G0 := by rw [hD]; exact if_pos rfl
  have Ds : ∀ j, j ≠ 0 → D j = F j := fun j h => by rw [hD]; exact if_neg h
  have dD : ∀ j, j < p + 4 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x :=
    fun j hj x hx => by
      rw [Ds (j + 1) (Nat.succ_ne_zero j)]
      by_cases h : j = 0
      · rw [h, D0]; exact dG0 x
      · rw [Ds j h]; exact dF j hj x hx
  have cD : ∀ j, j ≤ p + 4 → ContinuousOn (D j) (Icc 0 1) := fun j hj => by
    by_cases h : j = 0
    · rw [h, D0]; exact cG0.continuousOn
    · rw [Ds j h]; exact (hF j hj).1.continuousOn
  have eTop : D (p + 4) = F (p + 4) := Ds (p + 4) (by omega)
  have cTop : Continuous (D (p + 4)) := by rw [eTop]; exact (hF (p + 4) le_rfl).1
  have fin : Sem σ (D (p + 4)) 0 1 ≠ ⊤ := by rw [eTop]; exact hfin
  obtain ⟨Tw, hTw⟩ : ∃ Tw : TowG p σ, Tw.D = D := ⟨⟨D, dD, cD, cTop, fin⟩, rfl⟩
  obtain ⟨Md, m0, m1, m2, m3⟩ : ∃ Md : Med, Md.q = G0 ∧ Md.q1 = F 1 ∧ Md.q2 = F 2 ∧
      Md.q3 = F 3 :=
    ⟨⟨G0, F 1, F 2, F 3, μ, (hZ 0).hμ, dG0, c1, Gz, lb, dF 1 (by omega), dF 2 (by omega),
      c2.continuousOn, c3.continuousOn, c2.measurable⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨Md, Tw, ?_, ?_, ?_, ?_⟩, fun j hj x hx => ?_, ?_, fun x => ?_⟩
  · rw [hTw, D0, m0]
  · rw [hTw, Ds 1 (by omega), m1]
  · rw [hTw, Ds 2 (by omega), m2]
  · rw [hTw, Ds 3 (by omega), m3]
  · show Tw.D j x = F j x
    rw [hTw]
    by_cases h : j = 0
    · rw [h, D0]; exact GF x hx
    · rw [Ds j h]
  · show Tw.D (p + 4) = F (p + 4)
    rw [hTw, eTop]
  · show μ ≤ 1 + Md.q x
    rw [m0]; exact lb x

end PaperVerify.IM2

#print axioms PaperVerify.IM2.limit_med_G
