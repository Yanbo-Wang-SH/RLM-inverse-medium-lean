import PaperVerify.IM2StrongL2
import PaperVerify.IM2ConvexV

/-! # compactness of `Z` and existence of the minimizer for non-integer
`s = p + 4 + σ`, `0 < σ < 1` (weak top derivative)

The levels `D_0, …, D_{p+3}` have a uniformly convergent subsequence; the top levels are Cauchy
in `L²` (first-order fractional estimate), so they converge in `L²` and, along a subsequence,
almost everywhere; the limit is a medium of the class and the `H^s` distance to the reference
is lower semicontinuous.  This covers `σ ≤ 1/2`, where the top derivative need not be
continuous. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

theorem limit_fun_V {p : ℕ} {σ μ R : ℝ} (r : RefV p σ) (M : ℕ → MedV p σ)
    (hZ : ∀ n, (M n).InZV μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℕ → ℝ → ℝ,
      (∀ j ≤ p + 3, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
        (∀ x, 1 ≤ x → F j x = F j 1)) ∧
      ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
        |(M (φ n)).T.D j x - F j x| ≤ ε := by
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 2 * R ^ 2 + 2 * r.nsq := ⟨_, rfl⟩
  have hN20 : 0 ≤ N2 := by rw [hN2]; have := r.nsq_nonneg; positivity
  have hT : ∀ n, (M n).T.nsq ≤ N2 := fun n => by
    have h1 : (M n).T.nsq ≤ 2 * (M n).dist2 r + 2 * r.nsq := (M n).nsq_le r
    have := (hZ n).dist
    rw [hN2]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * Real.sqrt N2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have allb : ∀ n, ∀ j ≤ p + 3, ∀ x ∈ Icc (0:ℝ) 1, |(M n).T.D j x| ≤ Q := fun n j hj x hx => by
    have h1 := (M n).T.sup_tow (j := j) (by omega) hx
    have h2 := Real.sqrt_le_sqrt (hT n)
    rw [hQ]; linarith
  have lipb : ∀ n, ∀ j < p + 3, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - (M n).T.D j y| ≤ Q * |x - y| ^ (1:ℝ) := fun n j hj =>
    lip_of_deriv ((M n).T.cD j hj.le) ((M n).T.dD j hj) ((M n).T.cD (j + 1) (by omega))
      (fun t ht => allb n (j + 1) (by omega) t ht)
  have hol : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |(M n).T.D (p + 3) x - (M n).T.D (p + 3) y| ≤ Q * |x - y| ^ ((1:ℝ) / 2) := by
    intro n x hx y hy
    have main : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
        |(M n).T.D (p + 3) b - (M n).T.D (p + 3) a| ≤ Q * (b - a) ^ ((1:ℝ) / 2) := by
      intro a ha b hb hab
      have h1 := holder_half (M n).T.wTop (M n).T.iTop (M n).T.iTop2 ha hb hab
      have h2 := ((M n).T.term_le (j := p + 4) le_rfl).trans (hT n)
      have hba : 0 ≤ b - a := by linarith
      have h3 : ((M n).T.D (p + 3) b - (M n).T.D (p + 3) a) ^ 2 ≤ (b - a) * N2 :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hba)
      have h4 := Real.abs_le_sqrt h3
      rw [Real.sqrt_mul hba, Real.sqrt_eq_rpow (b - a)] at h4
      have h5 : (b - a) ^ ((1:ℝ) / 2) * Real.sqrt N2 ≤ Q * (b - a) ^ ((1:ℝ) / 2) := by
        rw [hQ]
        nlinarith [Real.rpow_nonneg hba ((1:ℝ) / 2), Real.sqrt_nonneg N2,
          mul_nonneg (Real.rpow_nonneg hba ((1:ℝ) / 2)) (Real.sqrt_nonneg N2)]
      linarith
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
      exact main x hx y hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact main y hy x hx h
  have key := unif_subseq_fam (f := fun j n x => (M n).T.D j (clamp x)) (Cb := Q) (C := Q)
    (a := fun j => if j = p + 3 then (1:ℝ) / 2 else 1) (p + 4)
    (fun j _ => by
      show 0 < (if j = p + 3 then (1:ℝ) / 2 else 1)
      split_ifs
      exacts [by norm_num, one_pos])
    (fun j hj n => ((M n).T.cD j (by omega)).comp_continuous continuous_clamp clamp_mem)
    (fun j hj n x hx => by
      show |(M n).T.D j (clamp x)| ≤ Q
      rw [clamp_of_mem hx]; exact allb n j (by omega) x hx)
    (fun j hj n x hx y hy => by
      show |(M n).T.D j (clamp x) - (M n).T.D j (clamp y)| ≤
        Q * |x - y| ^ (if j = p + 3 then (1:ℝ) / 2 else 1)
      rw [clamp_of_mem hx, clamp_of_mem hy]
      by_cases h : j = p + 3
      · rw [if_pos h, h]; exact hol n x hx y hy
      · rw [if_neg h]; exact lipb n j (by omega) x hx y hy)
  obtain ⟨φ, hφ, F, hF, hl⟩ := key
  refine ⟨φ, hφ, F, fun j hj => hF j (by omega), fun j hj ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl j (by omega) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have h := hN n hn x hx
  have e : (M (φ n)).T.D j (clamp x) = (M (φ n)).T.D j x := by rw [clamp_of_mem hx]
  rw [← e]; exact h

theorem limit_med_V {p : ℕ} {σ μ R : ℝ} (r : RefV p σ) (M : ℕ → MedV p σ)
    (hZ : ∀ n, (M n).InZV μ r R) {F : ℕ → ℝ → ℝ}
    (hF : ∀ j ≤ p + 3, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
      (∀ x, 1 ≤ x → F j x = F j 1))
    (hl : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - F j x| ≤ ε)
    {h : ℝ → ℝ} (hm : Measurable h) (ih : IntervalIntegrable h volume 0 1)
    (ih2 : IntervalIntegrable (fun x => h x ^ 2) volume 0 1) (hfin : Sem σ h 0 1 ≠ ⊤)
    (hwk : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      Tendsto (fun n => ∫ t in x..y, (M n).T.D (p + 4) t) atTop (𝓝 (∫ t in x..y, h t))) :
    ∃ Minf : MedV p σ, (∀ j ≤ p + 3, ∀ x ∈ Icc (0:ℝ) 1, Minf.T.D j x = F j x) ∧
      Minf.T.D (p + 4) = h ∧ ∀ x, μ ≤ 1 + Minf.q x := by
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have one : ∀ ε > 0, ∃ n : ℕ, ∀ j ≤ p + 3, ∀ x ∈ Icc (0:ℝ) 1,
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
  have L : ∀ j < p + 3, ∀ x ∈ Icc (0:ℝ) 1,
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
  have dF : ∀ j, j < p + 3 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (F j) (F (j + 1) x) x :=
    fun j hj x hx => by
      have ev : F j =ᶠ[𝓝 x] fun y => F j 0 + ∫ t in (0:ℝ)..y, F (j + 1) t := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact L j hj y (Ioo_subset_Icc_self hy)
      exact ((((hF (j + 1) (by omega)).1.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add
        (F j 0)).congr_of_eventuallyEq ev
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ → ℝ,
      D = fun j => if j = 0 then G0 else if j = p + 4 then h else F j := ⟨_, rfl⟩
  have D0 : D 0 = G0 := by rw [hD]; exact if_pos rfl
  have Dt : D (p + 4) = h := by
    rw [hD]
    show (if p + 4 = 0 then G0 else if p + 4 = p + 4 then h else F (p + 4)) = h
    rw [if_neg (by omega), if_pos rfl]
  have Ds : ∀ j, j ≠ 0 → j ≠ p + 4 → D j = F j := fun j h1 h2 => by
    rw [hD]
    show (if j = 0 then G0 else if j = p + 4 then h else F j) = F j
    rw [if_neg h1, if_neg h2]
  have dD : ∀ j, j < p + 3 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x :=
    fun j hj x hx => by
      rw [Ds (j + 1) (Nat.succ_ne_zero j) (by omega)]
      by_cases h1 : j = 0
      · rw [h1, D0]; exact dG0 x
      · rw [Ds j h1 (by omega)]; exact dF j hj x hx
  have cD : ∀ j, j ≤ p + 3 → ContinuousOn (D j) (Icc 0 1) := fun j hj => by
    by_cases h1 : j = 0
    · rw [h1, D0]; exact cG0.continuousOn
    · rw [Ds j h1 (by omega)]; exact (hF j hj).1.continuousOn
  have mTop : Measurable (D (p + 4)) := by rw [Dt]; exact hm
  have iTop : IntervalIntegrable (D (p + 4)) volume 0 1 := by rw [Dt]; exact ih
  have iTop2 : IntervalIntegrable (fun x => D (p + 4) x ^ 2) volume 0 1 := by
    rw [Dt]; exact ih2
  have fin : Sem σ (D (p + 4)) 0 1 ≠ ⊤ := by rw [Dt]; exact hfin
  have wTop : WDer (D (p + 3)) (D (p + 4)) 0 1 := by
    rw [Ds (p + 3) (by omega) (by omega), Dt]
    refine fun x hx y hy hxy => ?_
    have hc3 : ∀ z ∈ Icc (0:ℝ) 1, Tendsto (fun n => (M n).T.D (p + 3) z) atTop
        (𝓝 (F (p + 3) z)) := fun z hz => tendsto_of_unif fun ε hε => by
      obtain ⟨N, hN⟩ := hl (p + 3) le_rfl ε hε
      exact ⟨N, fun n hn => hN n hn z hz⟩
    have t1 := (hc3 y hy).sub (hc3 x hx)
    have e : ∀ n, (M n).T.D (p + 3) y - (M n).T.D (p + 3) x =
        ∫ t in x..y, (M n).T.D (p + 4) t := fun n => (M n).T.wTop x hx y hy hxy
    simp only [e] at t1
    exact tendsto_nhds_unique t1 (hwk x hx y hy hxy)
  obtain ⟨Tw, hTw⟩ : ∃ Tw : TowV p σ, Tw.D = D :=
    ⟨⟨D, dD, wTop, cD, mTop, iTop, iTop2, fin⟩, rfl⟩
  obtain ⟨Md, m0, m1, m2, m3⟩ : ∃ Md : Med, Md.q = G0 ∧ Md.q1 = F 1 ∧ Md.q2 = F 2 ∧
      Md.q3 = F 3 :=
    ⟨⟨G0, F 1, F 2, F 3, μ, (hZ 0).hμ, dG0, c1, Gz, lb, dF 1 (by omega), dF 2 (by omega),
      c2.continuousOn, c3.continuousOn, c2.measurable⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨Md, Tw, ?_, ?_, ?_, ?_⟩, fun j hj x hx => ?_, ?_, fun x => ?_⟩
  · rw [hTw, D0, m0]
  · rw [hTw, Ds 1 (by omega) (by omega), m1]
  · rw [hTw, Ds 2 (by omega) (by omega), m2]
  · rw [hTw, Ds 3 (by omega) (by omega), m3]
  · show Tw.D j x = F j x
    rw [hTw]
    by_cases h1 : j = 0
    · rw [h1, D0]; exact GF x hx
    · rw [Ds j h1 (by omega)]
  · show Tw.D (p + 4) = h
    rw [hTw, Dt]
  · show μ ≤ 1 + Md.q x
    rw [m0]; exact lb x

theorem limit_dist_V {p : ℕ} {σ μ R : ℝ} (r : RefV p σ) (M : ℕ → MedV p σ)
    (hZ : ∀ n, (M n).InZV μ r R) (Minf : MedV p σ)
    (hl : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - Minf.T.D j x| ≤ ε)
    (hL2 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∫ x in (0:ℝ)..1, ((M n).T.D (p + 4) x - Minf.T.D (p + 4) x) ^ 2 ≤ ε)
    (hae : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)),
      Tendsto (fun n => (M n).T.D (p + 4) x) atTop (𝓝 (Minf.T.D (p + 4) x))) :
    Minf.dist2 r ≤ R ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → TowV p σ, W = fun n => TowV.sub r (M n).T := ⟨_, rfl⟩
  obtain ⟨Wi, hWi⟩ : ∃ Wi : TowV p σ, Wi = TowV.sub r Minf.T := ⟨_, rfl⟩
  have WD : ∀ n j x, (W n).D j x = (M n).T.D j x - r.D j x := fun n j x => by rw [hW]; rfl
  have WiD : ∀ j x, Wi.D j x = Minf.T.D j x - r.D j x := fun j x => by rw [hWi]; rfl
  have hlsc := Sem_lsc_ae (σ := σ) (g := fun n => (W n).D (p + 4)) (G := Wi.D (p + 4))
    (fun n => (W n).mTop) (hae.mono fun x hx => by
      have h1 := hx.sub_const (r.D (p + 4) x)
      have e : (fun n => (W n).D (p + 4) x) =
          fun n => (M n).T.D (p + 4) x - r.D (p + 4) x := funext fun n => WD n (p + 4) x
      show Tendsto (fun n => (W n).D (p + 4) x) atTop (𝓝 (Wi.D (p + 4) x))
      rw [e, WiD]; exact h1)
  have Sfin : ∀ n, Sem σ ((W n).D (p + 4)) 0 1 ≠ ⊤ := fun n => (W n).fin
  have dn : ∀ n, (W n).nsq ≤ R ^ 2 := fun n => by rw [hW]; exact (hZ n).dist
  have hS : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, (Sem σ (Wi.D (p + 4)) 0 1).toReal ≤
      (Sem σ ((W n).D (p + 4)) 0 1).toReal + ε := fun ε hε => by
    by_cases h : (Sem σ (Wi.D (p + 4)) 0 1).toReal ≤ ε
    · exact ⟨0, fun n _ => by
        have : 0 ≤ (Sem σ ((W n).D (p + 4)) 0 1).toReal := ENNReal.toReal_nonneg
        linarith⟩
    · push_neg at h
      have h1 : ENNReal.ofReal ((Sem σ (Wi.D (p + 4)) 0 1).toReal - ε) <
          Sem σ (Wi.D (p + 4)) 0 1 :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) Wi.fin).2 (by linarith)
      have h2 := eventually_lt_of_lt_liminf (lt_of_lt_of_le h1 hlsc)
      obtain ⟨N, hN⟩ := eventually_atTop.1 h2
      refine ⟨N, fun n hn => ?_⟩
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (Sfin n)).1 (hN n hn)
      linarith
  have e : Minf.dist2 r = Wi.nsq := by rw [hWi]; rfl
  rw [e]
  refine eta_eps_le' (c := (p:ℝ) + 5) (sq_nonneg R) (by positivity) fun η hη ε hε => ?_
  obtain ⟨N1, hN1⟩ := unif_all (u := fun j n => (M n).T.D j) hl hε
  obtain ⟨N2, hN2⟩ := hS ε hε
  obtain ⟨N3, hN3⟩ := hL2 (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max N1 (max N2 N3) := ⟨_, rfl⟩
  have b := hN1 n (by rw [hn]; exact le_max_left _ _)
  have s := hN2 n (by rw [hn]; exact (le_max_left _ _).trans (le_max_right _ _))
  have l2 := hN3 n (by rw [hn]; exact (le_max_right _ _).trans (le_max_right _ _))
  have t : ∀ j ∈ Finset.range (p + 4), ∫ x in (0:ℝ)..1, Wi.D j x ^ 2 ≤
      (1 + η) * (∫ x in (0:ℝ)..1, (W n).D j x ^ 2) + (1 + 1 / η) * ε ^ 2 := fun j hj => by
    have hj' : j ≤ p + 3 := by have := Finset.mem_range.1 hj; omega
    exact int_sq_eta (Wi.cD j hj') ((W n).cD j hj') (fun x hx => by
      rw [WiD, WD, show Minf.T.D j x - r.D j x - ((M n).T.D j x - r.D j x) =
        -((M n).T.D j x - Minf.T.D j x) by ring, abs_neg]
      exact b j hj' x hx) hη
  have hsum := Finset.sum_le_sum t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  have ttop := int_sq_eta2 Wi.iTop2 (W n).iTop2
    (ii_sq_sub Wi.iTop (W n).iTop Wi.iTop2 (W n).iTop2) hη
  have etop : ∫ x in (0:ℝ)..1, (Wi.D (p + 4) x - (W n).D (p + 4) x) ^ 2 =
      ∫ x in (0:ℝ)..1, ((M n).T.D (p + 4) x - Minf.T.D (p + 4) x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by
      show (Wi.D (p + 4) x - (W n).D (p + 4) x) ^ 2 = _
      rw [WiD, WD]; ring
  rw [etop] at ttop
  have h1e : 0 ≤ 1 + 1 / η := by positivity
  have l2' := mul_le_mul_of_nonneg_left l2 h1e
  have dnn := dn n
  unfold TowV.nsq at dnn ⊢
  rw [Finset.sum_range_succ] at dnn ⊢
  have hSn0 : 0 ≤ (Sem σ ((W n).D (p + 4)) 0 1).toReal := ENNReal.toReal_nonneg
  have p1 := mul_nonneg hη.le hSn0
  have p2 := mul_le_mul_of_nonneg_left dnn (by linarith : 0 ≤ 1 + η)
  linarith

theorem Z_compact_V {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 < σ) (r : RefV p σ) (M : ℕ → MedV p σ)
    (hZ : ∀ n, (M n).InZV μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Minf : MedV p σ, Minf.InZV μ r R ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |(M (φ n)).q x - Minf.q x| ≤ ε := by
  obtain ⟨φ, hφ, F, hF, hl⟩ := limit_fun_V r M hZ
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 2 * R ^ 2 + 2 * r.nsq := ⟨_, rfl⟩
  have hN20 : 0 ≤ N2 := by rw [hN2]; have := r.nsq_nonneg; positivity
  have hT : ∀ n, (M n).T.nsq ≤ N2 := fun n => by
    have h1 : (M n).T.nsq ≤ 2 * (M n).dist2 r + 2 * r.nsq := (M n).nsq_le r
    have := (hZ n).dist
    rw [hN2]; linarith
  have hC : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ k ≥ N0,
      ∫ x in (0:ℝ)..1, ((M (φ n)).T.D (p + 4) x - (M (φ k)).T.D (p + 4) x) ^ 2 ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (2 * 401 * (4 * N2 + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hδe : 2 * 401 * (4 * N2 + 1) * δ = ε := by rw [hδ]; field_simp
    obtain ⟨N, hN0, hNδ⟩ : ∃ N : ℕ, 0 < N ∧ (N:ℝ) ^ (-(2 * σ)) ≤ δ := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * σ)).comp
        tendsto_natCast_atTop_atTop
      obtain ⟨N, hN1, hN2'⟩ := ((h1.eventually (Iic_mem_nhds hδ0)).and
        (eventually_gt_atTop 0)).exists
      exact ⟨N, hN2', hN1⟩
    have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN0
    obtain ⟨e', he'⟩ : ∃ e' : ℝ, e' = Real.sqrt (ε / (3200 * (N:ℝ) ^ 2)) := ⟨_, rfl⟩
    have he'0 : 0 < e' := by rw [he']; exact Real.sqrt_pos.2 (by positivity)
    have he3 : 3200 * (N:ℝ) ^ 2 * e' ^ 2 = ε := by
      rw [he', Real.sq_sqrt (by positivity)]; field_simp
    obtain ⟨N0, hN0'⟩ := hl (p + 3) le_rfl e' he'0
    refine ⟨N0, fun n hn k hk => ?_⟩
    obtain ⟨W, hW⟩ : ∃ W : TowV p σ, W = TowV.sub (M (φ k)).T (M (φ n)).T := ⟨_, rfl⟩
    have WD : ∀ j x, W.D j x = (M (φ n)).T.D j x - (M (φ k)).T.D j x := fun j x => by
      rw [hW]; rfl
    have h1 := order1_frac hσ0.le (W.cD (p + 3) le_rfl) W.wTop W.iTop W.iTop2 W.fin N hN0
    have hS : (Sem σ (W.D (p + 4)) 0 1).toReal ≤ 4 * N2 := by
      have a := W.sem_le
      have b : W.nsq ≤ 2 * (M (φ n)).T.nsq + 2 * (M (φ k)).T.nsq := by
        rw [hW]; exact TowV.sub_nsq_le _ _
      linarith [hT (φ n), hT (φ k)]
    have hu : ∫ x in (0:ℝ)..1, W.D (p + 3) x ^ 2 ≤ (2 * e') ^ 2 := by
      have h2 := PaperVerify.InterpFrac.int_le_const zero_le_one (W.cD (p + 3) le_rfl)
        (c := 2 * e') (fun x hx => by
          rw [WD]
          have a := abs_le.1 (hN0' n hn x hx)
          have b := abs_le.1 (hN0' k hk x hx)
          rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2])
      rw [sub_zero, one_mul] at h2
      exact h2
    have e : ∫ x in (0:ℝ)..1, ((M (φ n)).T.D (p + 4) x - (M (φ k)).T.D (p + 4) x) ^ 2 =
        ∫ x in (0:ℝ)..1, W.D (p + 4) x ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by
        show _ = W.D (p + 4) x ^ 2
        rw [WD]
    rw [e]
    have hA : 400 * (N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, W.D (p + 3) x ^ 2) ≤ ε / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 400 * (N:ℝ) ^ 2)
      have e4 : 400 * (N:ℝ) ^ 2 * (2 * e') ^ 2 = (3200 * (N:ℝ) ^ 2 * e' ^ 2) / 2 := by ring
      rw [e4, he3] at h3
      exact h3
    have hB : 401 * ((N:ℝ) ^ (-(2 * σ)) * (Sem σ (W.D (p + 4)) 0 1).toReal) ≤ ε / 2 := by
      have h4 : (N:ℝ) ^ (-(2 * σ)) * (Sem σ (W.D (p + 4)) 0 1).toReal ≤ δ * (4 * N2) :=
        mul_le_mul hNδ hS ENNReal.toReal_nonneg hδ0.le
      nlinarith
    linarith
  obtain ⟨h, hm, ih, ih2, hL2, ψ, hψ, hae⟩ :=
    L2_cauchy_limit (g := fun n => (M (φ n)).T.D (p + 4)) (fun n => (M (φ n)).T.iTop)
      (fun n => (M (φ n)).T.iTop2) hC
  have hfin : Sem σ h 0 1 ≠ ⊤ := by
    have hlsc := Sem_lsc_ae (σ := σ) (g := fun n => (M (φ (ψ n))).T.D (p + 4)) (G := h)
      (fun n => (M (φ (ψ n))).T.mTop) hae
    have hb : ∀ n, Sem σ ((M (φ (ψ n))).T.D (p + 4)) 0 1 ≤ ENNReal.ofReal N2 := fun n => by
      rw [← ENNReal.ofReal_toReal (M (φ (ψ n))).T.fin]
      exact ENNReal.ofReal_le_ofReal (((M (φ (ψ n))).T.sem_le).trans (hT _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hlsc.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb)))
  have hwk : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      Tendsto (fun n => ∫ t in x..y, (M (φ (ψ n))).T.D (p + 4) t) atTop
        (𝓝 (∫ t in x..y, h t)) := fun x hx y hy hxy => tendsto_of_unif fun ε hε => by
    obtain ⟨N, hN⟩ := hL2 (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    exact int_close (M (φ (ψ n))).T.iTop ih
      (ii_sq_sub (M (φ (ψ n))).T.iTop ih (M (φ (ψ n))).T.iTop2 ih2)
      (hN (ψ n) (le_trans hn (hψ.id_le n))) hε.le hx hy hxy
  have hl2 : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M (φ (ψ n))).T.D j x - F j x| ≤ ε := fun j hj ε hε => by
    obtain ⟨N, hN⟩ := hl j hj ε hε
    exact ⟨N, fun n hn x hx => hN (ψ n) (le_trans hn (hψ.id_le n)) x hx⟩
  obtain ⟨Minf, hD, hTop, lb⟩ := limit_med_V r (fun n => M (φ (ψ n)))
    (fun n => hZ (φ (ψ n))) hF hl2 hm ih ih2 hfin hwk
  have hl' : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M (φ (ψ n))).T.D j x - Minf.T.D j x| ≤ ε := fun j hj ε hε => by
    obtain ⟨N, hN⟩ := hl2 j hj ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [hD j hj x hx]; exact hN n hn x hx
  have hL2' : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∫ x in (0:ℝ)..1, ((M (φ (ψ n))).T.D (p + 4) x - Minf.T.D (p + 4) x) ^ 2 ≤ ε :=
    fun ε hε => by
      obtain ⟨N, hN⟩ := hL2 ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [hTop]
      exact hN (ψ n) (le_trans hn (hψ.id_le n))
  have hae' : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)),
      Tendsto (fun n => (M (φ (ψ n))).T.D (p + 4) x) atTop (𝓝 (Minf.T.D (p + 4) x)) := by
    rw [hTop]; exact hae
  refine ⟨fun n => φ (ψ n), fun a b hab => hφ (hψ hab), Minf, ⟨(hZ 0).hμ, lb,
    limit_dist_V r (fun n => M (φ (ψ n))) (fun n => hZ (φ (ψ n))) Minf hl' hL2' hae'⟩,
    fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl' 0 (by omega) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have h9 := hN n hn x hx
  have a : (M (φ (ψ n))).T.D 0 x = (M (φ (ψ n))).q x := congrFun (M (φ (ψ n))).e0 x
  have b : Minf.T.D 0 x = Minf.q x := congrFun Minf.e0 x
  rw [a, b] at h9
  exact h9

theorem exists_minimizer_V {p : ℕ} {σ μ R : ℝ} (hσ0 : 0 < σ) (r : RefV p σ) {Md : MedV p σ}
    (hZd : Md.InZV μ r R) {y : ℝ → ℂ} {K δ : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) :
    ∃ M : MedV p σ, M.InZV μ r R ∧ ∀ M' : MedV p σ, M'.InZV μ r R →
      Yn K (fun k => Fdat M.q k - y k) ≤ Yn K (fun k => Fdat M'.q k - y k) := by
  have hμ := hZd.hμ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrV r R := ⟨_, rfl⟩
  have toZ : ∀ M : MedV p σ, M.InZV μ r R → M.InZ μ Q := fun M h => by
    rw [hQ]; exact MedV.InZV.toInZ M h
  have hzd := toZ Md hZd
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = (2 * Real.exp (Q / μ)) ^ 2 / μ := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have aξ : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have adm : ∀ M : MedV p σ, M.InZV μ r R → YAdm K (fun k => Fdat M.q k - y k) := fun M h => by
    have e : (fun k => Fdat M.q k - y k) =
        fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
    rw [e]; exact (YAdm_Fdiff hzd (toZ M h) K).sub aξ
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t | ∃ M : MedV p σ, M.InZV μ r R ∧
      t = Yn K (fun k => Fdat M.q k - y k)} := ⟨_, rfl⟩
  have hne : S.Nonempty := by rw [hS]; exact ⟨_, Md, hZd, rfl⟩
  have hbdd : BddBelow S := ⟨0, by
    rw [hS]; rintro t ⟨M, -, rfl⟩; exact Yn_nonneg K _⟩
  have hseq : ∀ n : ℕ, ∃ M : MedV p σ, M.InZV μ r R ∧
      Yn K (fun k => Fdat M.q k - y k) < sInf S + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨t, ht, hlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1))
    rw [hS] at ht
    obtain ⟨M, hM, rfl⟩ := ht
    exact ⟨M, hM, hlt⟩
  choose Mn hMn hJn using hseq
  obtain ⟨φ, hφ, Minf, hZinf, hconv⟩ := Z_compact_V hσ0 r Mn hMn
  have hzinf := toZ Minf hZinf
  have hJinf : Yn K (fun k => Fdat Minf.q k - y k) ≤ sInf S := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt 2 * (|K| * Cf) + 1 := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; positivity
    obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = η / (2 * c) := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεd]; positivity
    have hcε : c * ε = η / 2 := by rw [hεd]; field_simp
    obtain ⟨N, hN⟩ := hconv ε hε
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / η)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max N n0 := ⟨_, rfl⟩
    have hnN : N ≤ n := by rw [hn]; exact le_max_left _ _
    have hnn0 : n0 ≤ n := by rw [hn]; exact le_max_right _ _
    have hclose := hN n hnN
    have hzn := toZ (Mn (φ n)) (hMn (φ n))
    have hL1 : ∫ t in (0:ℝ)..1, |Minf.q t - (Mn (φ n)).q t| ≤ ε := by
      have := intervalIntegral.integral_mono_on zero_le_one
        (f := fun t => |Minf.q t - (Mn (φ n)).q t|) (g := fun _ => ε)
        ((Minf.qc.sub (Mn (φ n)).qc).abs.intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume)) (fun x hx => by
          show |Minf.q x - (Mn (φ n)).q x| ≤ ε
          rw [abs_sub_comm]; exact hclose x hx)
      simpa using this
    have hL0 : 0 ≤ ∫ t in (0:ℝ)..1, |Minf.q t - (Mn (φ n)).q t| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have hdiff : ∀ k ∈ Ioc 0 K, ‖Fdat Minf.q k - Fdat (Mn (φ n)).q k‖ ≤ |K| * Cf * ε :=
      fun k hk => by
        have h1 := Fdiff_le hzn hzinf hk.1.ne'
        rw [← hCf, abs_of_pos hk.1] at h1
        refine h1.trans ?_
        have hkK : k ≤ |K| := hk.2.trans (le_abs_self K)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hkK hCf0) hL1 hL0 (by positivity)
    have hYd := Yn_le_of_bound (K := K) (by positivity : 0 ≤ |K| * Cf * ε) hdiff
    have hadd := Yn_add_le (adm _ (hMn (φ n))) (YAdm_Fdiff hzn hzinf K)
    have e : (fun k => Fdat (Mn (φ n)).q k - y k + (Fdat Minf.q k - Fdat (Mn (φ n)).q k)) =
        fun k => Fdat Minf.q k - y k := by funext k; ring
    rw [e] at hadd
    have hJ := hJn (φ n)
    have hφn : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
    have hn0' : (2 / η : ℝ) < (n : ℝ) + 1 := by
      have : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn0
      linarith
    have h1n : 1 / ((φ n : ℝ) + 1) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hn0'
      nlinarith
    have h2 : Real.sqrt 2 * (|K| * Cf * ε) ≤ c * ε := by
      rw [hc]; nlinarith [Real.sqrt_nonneg 2]
    linarith
  refine ⟨Minf, hZinf, fun M' hM' => hJinf.trans (csInf_le hbdd ?_)⟩
  rw [hS]; exact ⟨M', hM', rfl⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.Z_compact_V
#print axioms PaperVerify.IM2.exists_minimizer_V
