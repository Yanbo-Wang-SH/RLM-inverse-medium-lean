import PaperVerify.IM2CompactW1

/-! # compactness of `Z` and existence of the minimizer for integer `s = p + 4`
(weak top derivative)

The uniform limit of the levels `D_0, …, D_{p+3}` together with the weak `L²` limit of the top
level is again a medium of the class, and the `H^s` distance to the reference is lower
semicontinuous.  `p = 0` is the case `s = 4`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

theorem limit_med_W {p : ℕ} {μ R : ℝ} (r : RefW p) (M : ℕ → MedW p)
    (hZ : ∀ n, (M n).InZW μ r R) {F : ℕ → ℝ → ℝ}
    (hF : ∀ j ≤ p + 3, Continuous (F j) ∧ (∀ x, x ≤ 0 → F j x = F j 0) ∧
      (∀ x, 1 ≤ x → F j x = F j 1))
    (hl : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - F j x| ≤ ε)
    {hd : ℝ → ℝ} (ihd : IntervalIntegrable hd volume 0 1)
    (ihd2 : IntervalIntegrable (fun x => hd x ^ 2) volume 0 1)
    (hwk : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      Tendsto (fun n => ∫ t in x..y, ((M n).T.D (p + 4) t - r.D (p + 4) t)) atTop
        (𝓝 (∫ t in x..y, hd t))) :
    ∃ Minf : MedW p, (∀ j ≤ p + 3, ∀ x ∈ Icc (0:ℝ) 1, Minf.T.D j x = F j x) ∧
      (Minf.T.D (p + 4) = fun x => hd x - -r.D (p + 4) x) ∧ ∀ x, μ ≤ 1 + Minf.q x := by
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
  obtain ⟨top, htop⟩ : ∃ top : ℝ → ℝ, top = fun x => hd x - -r.D (p + 4) x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ → ℝ,
      D = fun j => if j = 0 then G0 else if j = p + 4 then top else F j := ⟨_, rfl⟩
  have D0 : D 0 = G0 := by rw [hD]; exact if_pos rfl
  have Dt : D (p + 4) = top := by
    rw [hD]
    show (if p + 4 = 0 then G0 else if p + 4 = p + 4 then top else F (p + 4)) = top
    rw [if_neg (by omega), if_pos rfl]
  have Ds : ∀ j, j ≠ 0 → j ≠ p + 4 → D j = F j := fun j h h' => by
    rw [hD]
    show (if j = 0 then G0 else if j = p + 4 then top else F j) = F j
    rw [if_neg h, if_neg h']
  have dD : ∀ j, j < p + 3 → ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x :=
    fun j hj x hx => by
      rw [Ds (j + 1) (Nat.succ_ne_zero j) (by omega)]
      by_cases h : j = 0
      · rw [h, D0]; exact dG0 x
      · rw [Ds j h (by omega)]; exact dF j hj x hx
  have cD : ∀ j, j ≤ p + 3 → ContinuousOn (D j) (Icc 0 1) := fun j hj => by
    by_cases h : j = 0
    · rw [h, D0]; exact cG0.continuousOn
    · rw [Ds j h (by omega)]; exact (hF j hj).1.continuousOn
  have ir : IntervalIntegrable (fun x => -r.D (p + 4) x) volume 0 1 := r.iTop.neg
  have ir2 : IntervalIntegrable (fun x => (-r.D (p + 4) x) ^ 2) volume 0 1 := by
    simpa only [neg_sq] using r.iTop2
  have iTop : IntervalIntegrable (D (p + 4)) volume 0 1 := by
    rw [Dt, htop]; exact ihd.sub ir
  have iTop2 : IntervalIntegrable (fun x => D (p + 4) x ^ 2) volume 0 1 := by
    rw [Dt, htop]; exact ii_sq_sub ihd ir ihd2 ir2
  have wTop : WDer (D (p + 3)) (D (p + 4)) 0 1 := by
    rw [Ds (p + 3) (by omega) (by omega), Dt, htop]
    refine fun x hx y hy hxy => ?_
    show F (p + 3) y - F (p + 3) x = ∫ t in x..y, (hd t - -r.D (p + 4) t)
    have sub : uIcc x y ⊆ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 hy.2
    have hc3 : ∀ z ∈ Icc (0:ℝ) 1, Tendsto (fun n => (M n).T.D (p + 3) z) atTop
        (𝓝 (F (p + 3) z)) := fun z hz => tendsto_of_unif fun ε hε => by
      obtain ⟨N, hN⟩ := hl (p + 3) le_rfl ε hε
      exact ⟨N, fun n hn => hN n hn z hz⟩
    have t1 := (hc3 y hy).sub (hc3 x hx)
    have e : ∀ n, (M n).T.D (p + 3) y - (M n).T.D (p + 3) x =
        (∫ t in x..y, ((M n).T.D (p + 4) t - r.D (p + 4) t)) + ∫ t in x..y, r.D (p + 4) t :=
      fun n => by
        rw [intervalIntegral.integral_sub (((M n).T.iTop).mono_set sub) (r.iTop.mono_set sub),
          (M n).T.wTop x hx y hy hxy]
        ring
    simp only [e] at t1
    have t2 := (hwk x hx y hy hxy).add_const (∫ t in x..y, r.D (p + 4) t)
    have := tendsto_nhds_unique t1 t2
    rw [this, intervalIntegral.integral_sub (ihd.mono_set sub) (ir.mono_set sub),
      intervalIntegral.integral_neg]
    ring
  obtain ⟨Tw, hTw⟩ : ∃ Tw : TowW p, Tw.D = D := ⟨⟨D, dD, wTop, cD, iTop, iTop2⟩, rfl⟩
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
    by_cases h : j = 0
    · rw [h, D0]; exact GF x hx
    · rw [Ds j h (by omega)]
  · show Tw.D (p + 4) = _
    rw [hTw, Dt, htop]
  · show μ ≤ 1 + Md.q x
    rw [m0]; exact lb x

theorem limit_dist_W {p : ℕ} {μ R : ℝ} (r : RefW p) (M : ℕ → MedW p)
    (hZ : ∀ n, (M n).InZW μ r R) (Minf : MedW p)
    (hl : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - Minf.T.D j x| ≤ ε)
    (htop : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∫ x in (0:ℝ)..1, (Minf.T.D (p + 4) x - r.D (p + 4) x) ^ 2 ≤
        (∫ x in (0:ℝ)..1, ((M n).T.D (p + 4) x - r.D (p + 4) x) ^ 2) + ε) :
    Minf.dist2 r ≤ R ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → TowW p, W = fun n => TowW.sub r (M n).T := ⟨_, rfl⟩
  obtain ⟨Wi, hWi⟩ : ∃ Wi : TowW p, Wi = TowW.sub r Minf.T := ⟨_, rfl⟩
  have WD : ∀ n j x, (W n).D j x = (M n).T.D j x - r.D j x := fun n j x => by rw [hW]; rfl
  have WiD : ∀ j x, Wi.D j x = Minf.T.D j x - r.D j x := fun j x => by rw [hWi]; rfl
  have dn : ∀ n, (W n).nsq ≤ R ^ 2 := fun n => by rw [hW]; exact (hZ n).dist
  have e : Minf.dist2 r = Wi.nsq := by rw [hWi]; rfl
  rw [e]
  refine eta_eps_le' (c := (p:ℝ) + 4) (sq_nonneg R) (by positivity) fun η hη ε hε => ?_
  obtain ⟨N1, hN1⟩ := unif_all (u := fun j n => (M n).T.D j) hl hε
  obtain ⟨N2, hN2⟩ := htop ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max N1 N2 := ⟨_, rfl⟩
  have b := hN1 n (by rw [hn]; exact le_max_left _ _)
  have s := hN2 n (by rw [hn]; exact le_max_right _ _)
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
  have s' : ∫ x in (0:ℝ)..1, Wi.D (p + 4) x ^ 2 ≤
      (∫ x in (0:ℝ)..1, (W n).D (p + 4) x ^ 2) + ε := by
    have e1 : ∫ x in (0:ℝ)..1, Wi.D (p + 4) x ^ 2 =
        ∫ x in (0:ℝ)..1, (Minf.T.D (p + 4) x - r.D (p + 4) x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by
        show Wi.D (p + 4) x ^ 2 = _
        rw [WiD]
    have e2 : ∫ x in (0:ℝ)..1, (W n).D (p + 4) x ^ 2 =
        ∫ x in (0:ℝ)..1, ((M n).T.D (p + 4) x - r.D (p + 4) x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by
        show (W n).D (p + 4) x ^ 2 = _
        rw [WD]
    rw [e1, e2]; exact s
  have dnn := dn n
  unfold TowW.nsq at dnn ⊢
  rw [Finset.sum_range_succ] at dnn ⊢
  have hB0 : 0 ≤ ∫ x in (0:ℝ)..1, (W n).D (p + 4) x ^ 2 := int_sq_nonneg _
  have p1 := mul_nonneg hη.le hB0
  have p2 := mul_le_mul_of_nonneg_left dnn (by linarith : 0 ≤ 1 + η)
  linarith

theorem Z_compact_W {p : ℕ} {μ R : ℝ} (r : RefW p) (M : ℕ → MedW p)
    (hZ : ∀ n, (M n).InZW μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Minf : MedW p, Minf.InZW μ r R ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |(M (φ n)).q x - Minf.q x| ≤ ε := by
  obtain ⟨φ, hφ, F, hF, hl⟩ := limit_fun_W r M hZ
  obtain ⟨W, hW⟩ : ∃ W : ℕ → TowW p, W = fun n => TowW.sub r (M (φ n)).T := ⟨_, rfl⟩
  have WD : ∀ n x, (W n).D (p + 4) x = (M (φ n)).T.D (p + 4) x - r.D (p + 4) x :=
    fun n x => by rw [hW]; rfl
  have hb : ∀ n, ∫ x in (0:ℝ)..1, (W n).D (p + 4) x ^ 2 ≤ R ^ 2 := fun n => by
    have h1 := (W n).term_le (j := p + 4) le_rfl
    have h2 : (W n).nsq ≤ R ^ 2 := by rw [hW]; exact (hZ (φ n)).dist
    linarith
  obtain ⟨ψ, hψ, hd, ihd, ihd2, hwk, hlsc⟩ := L2_weak_limit (g := fun n => (W n).D (p + 4))
    (fun n => (W n).iTop) (fun n => (W n).iTop2) hb
  have hl2 : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M (φ (ψ n))).T.D j x - F j x| ≤ ε := fun j hj ε hε => by
    obtain ⟨N, hN⟩ := hl j hj ε hε
    exact ⟨N, fun n hn x hx => hN (ψ n) (le_trans hn (hψ.id_le n)) x hx⟩
  have hwk2 : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      Tendsto (fun n => ∫ t in x..y, ((M (φ (ψ n))).T.D (p + 4) t - r.D (p + 4) t)) atTop
        (𝓝 (∫ t in x..y, hd t)) := fun x hx y hy hxy => by
    have h := hwk x hx y hy hxy
    simpa only [WD] using h
  obtain ⟨Minf, hD, hTop, lb⟩ := limit_med_W r (fun n => M (φ (ψ n)))
    (fun n => hZ (φ (ψ n))) hF hl2 ihd ihd2 hwk2
  have hl' : ∀ j ≤ p + 3, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M (φ (ψ n))).T.D j x - Minf.T.D j x| ≤ ε := fun j hj ε hε => by
    obtain ⟨N, hN⟩ := hl2 j hj ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [hD j hj x hx]; exact hN n hn x hx
  have htop : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∫ x in (0:ℝ)..1, (Minf.T.D (p + 4) x - r.D (p + 4) x) ^ 2 ≤
        (∫ x in (0:ℝ)..1, ((M (φ (ψ n))).T.D (p + 4) x - r.D (p + 4) x) ^ 2) + ε :=
    fun ε hε => by
      obtain ⟨N, hN⟩ := hlsc ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      have e1 : ∫ x in (0:ℝ)..1, (Minf.T.D (p + 4) x - r.D (p + 4) x) ^ 2 =
          ∫ x in (0:ℝ)..1, hd x ^ 2 :=
        intervalIntegral.integral_congr fun x _ => by
          show (Minf.T.D (p + 4) x - r.D (p + 4) x) ^ 2 = hd x ^ 2
          have e0 : Minf.T.D (p + 4) x = hd x - -r.D (p + 4) x := congrFun hTop x
          rw [e0]; ring
      have e2 : ∫ x in (0:ℝ)..1, ((M (φ (ψ n))).T.D (p + 4) x - r.D (p + 4) x) ^ 2 =
          ∫ x in (0:ℝ)..1, (W (ψ n)).D (p + 4) x ^ 2 :=
        intervalIntegral.integral_congr fun x _ => by
          show _ = (W (ψ n)).D (p + 4) x ^ 2
          rw [WD]
      rw [e1, e2]; exact h
  refine ⟨fun n => φ (ψ n), fun a b hab => hφ (hψ hab), Minf, ⟨(hZ 0).hμ, lb,
    limit_dist_W r (fun n => M (φ (ψ n))) (fun n => hZ (φ (ψ n))) Minf hl' htop⟩,
    fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl' 0 (by omega) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have h := hN n hn x hx
  have a : (M (φ (ψ n))).T.D 0 x = (M (φ (ψ n))).q x := congrFun (M (φ (ψ n))).e0 x
  have b : Minf.T.D 0 x = Minf.q x := congrFun Minf.e0 x
  rw [a, b] at h
  exact h

theorem exists_minimizer_W {p : ℕ} {μ R : ℝ} (r : RefW p) {Md : MedW p}
    (hZd : Md.InZW μ r R) {y : ℝ → ℂ} {K δ : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) :
    ∃ M : MedW p, M.InZW μ r R ∧ ∀ M' : MedW p, M'.InZW μ r R →
      Yn K (fun k => Fdat M.q k - y k) ≤ Yn K (fun k => Fdat M'.q k - y k) := by
  have hμ := hZd.hμ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrW r R := ⟨_, rfl⟩
  have toZ : ∀ M : MedW p, M.InZW μ r R → M.InZ μ Q := fun M h => by
    rw [hQ]; exact MedW.InZW.toInZ M h
  have hzd := toZ Md hZd
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = (2 * Real.exp (Q / μ)) ^ 2 / μ := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have aξ : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have adm : ∀ M : MedW p, M.InZW μ r R → YAdm K (fun k => Fdat M.q k - y k) := fun M h => by
    have e : (fun k => Fdat M.q k - y k) =
        fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
    rw [e]; exact (YAdm_Fdiff hzd (toZ M h) K).sub aξ
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t | ∃ M : MedW p, M.InZW μ r R ∧
      t = Yn K (fun k => Fdat M.q k - y k)} := ⟨_, rfl⟩
  have hne : S.Nonempty := by rw [hS]; exact ⟨_, Md, hZd, rfl⟩
  have hbdd : BddBelow S := ⟨0, by
    rw [hS]; rintro t ⟨M, -, rfl⟩; exact Yn_nonneg K _⟩
  have hseq : ∀ n : ℕ, ∃ M : MedW p, M.InZW μ r R ∧
      Yn K (fun k => Fdat M.q k - y k) < sInf S + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨t, ht, hlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1))
    rw [hS] at ht
    obtain ⟨M, hM, rfl⟩ := ht
    exact ⟨M, hM, hlt⟩
  choose Mn hMn hJn using hseq
  obtain ⟨φ, hφ, Minf, hZinf, hconv⟩ := Z_compact_W r Mn hMn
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

#print axioms PaperVerify.IM2.Z_compact_W
#print axioms PaperVerify.IM2.exists_minimizer_W
