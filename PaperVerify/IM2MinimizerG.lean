import PaperVerify.IM2CompactG2

/-! # compactness of `Z` and existence of the minimizer for `s = p + 4 + σ`,
`1/2 < σ`

`Z_compact_G`: every sequence in `Z` has a subsequence converging uniformly on `[0,1]` to an
element of `Z`.  `exists_minimizer_G`: the data misfit attains its minimum on `Z`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma eta_eps_le' {D R2 c : ℝ} (hR : 0 ≤ R2) (hc0 : 0 ≤ c)
    (h : ∀ η > 0, ∀ ε > 0, D ≤ (1 + η) * R2 + c * (1 + 1 / η) * ε ^ 2 + ε) : D ≤ R2 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = δ / (2 * (R2 + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  obtain ⟨cc, hcd⟩ : ∃ cc : ℝ, cc = c * (1 + 1 / η) + 1 := ⟨_, rfl⟩
  have hc : 0 < cc := by rw [hcd]; positivity
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = min 1 (δ / (2 * cc)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεd]; exact min_le_left _ _
  have hε2 : cc * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * cc) := by rw [hεd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη2 : η * R2 ≤ δ / 2 := by
    have h1 : η * (R2 + 1) = δ / 2 := by rw [hηd]; field_simp
    nlinarith
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have h3 := h η hη ε hε
  have h4 : c * (1 + 1 / η) * ε ^ 2 + ε ≤ cc * ε := by
    have : c * (1 + 1 / η) * ε ^ 2 ≤ c * (1 + 1 / η) * ε :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [hcd]; linarith
  linarith

theorem limit_dist_G {p : ℕ} {σ μ R : ℝ} (r : RefG p σ) (M : ℕ → MedG p σ)
    (hZ : ∀ n, (M n).InZG μ r R) (Minf : MedG p σ)
    (hl : ∀ j ≤ p + 4, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M n).T.D j x - Minf.T.D j x| ≤ ε) :
    Minf.dist2 r ≤ R ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → TowG p σ, W = fun n => TowG.sub r (M n).T := ⟨_, rfl⟩
  obtain ⟨Wi, hWi⟩ : ∃ Wi : TowG p σ, Wi = TowG.sub r Minf.T := ⟨_, rfl⟩
  have WD : ∀ n j x, (W n).D j x = (M n).T.D j x - r.D j x := fun n j x => by rw [hW]; rfl
  have WiD : ∀ j x, Wi.D j x = Minf.T.D j x - r.D j x := fun j x => by rw [hWi]; rfl
  have hlimpt : ∀ x ∈ Ioc (0:ℝ) 1, Tendsto (fun n => (W n).D (p + 4) x) atTop
      (𝓝 (Wi.D (p + 4) x)) := fun x hx => tendsto_of_unif fun ε hε => by
    obtain ⟨N, hN⟩ := hl (p + 4) le_rfl ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn x (Ioc_subset_Icc_self hx)
    rw [WD, WiD]
    rwa [show (M n).T.D (p + 4) x - r.D (p + 4) x - (Minf.T.D (p + 4) x - r.D (p + 4) x) =
      (M n).T.D (p + 4) x - Minf.T.D (p + 4) x by ring]
  have hlsc := Sem_lsc (σ := σ) (g := fun n => (W n).D (p + 4)) (G := Wi.D (p + 4))
    (fun n => (W n).cTop) hlimpt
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
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max N1 N2 := ⟨_, rfl⟩
  have b := hN1 n (by rw [hn]; exact le_max_left _ _)
  have s := hN2 n (by rw [hn]; exact le_max_right _ _)
  have t : ∀ j ∈ Finset.range (p + 5), ∫ x in (0:ℝ)..1, Wi.D j x ^ 2 ≤
      (1 + η) * (∫ x in (0:ℝ)..1, (W n).D j x ^ 2) + (1 + 1 / η) * ε ^ 2 := fun j hj => by
    have hj' : j ≤ p + 4 := by have := Finset.mem_range.1 hj; omega
    exact int_sq_eta (Wi.cD j hj') ((W n).cD j hj') (fun x hx => by
      rw [WiD, WD, show Minf.T.D j x - r.D j x - ((M n).T.D j x - r.D j x) =
        -((M n).T.D j x - Minf.T.D j x) by ring, abs_neg]
      exact b j hj' x hx) hη
  have hsum := Finset.sum_le_sum t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  have dnn := dn n
  unfold TowG.nsq at dnn ⊢
  have hSn0 : 0 ≤ (Sem σ ((W n).D (p + 4)) 0 1).toReal := ENNReal.toReal_nonneg
  have p1 := mul_nonneg hη.le hSn0
  have p2 := mul_le_mul_of_nonneg_left dnn (by linarith : 0 ≤ 1 + η)
  linarith

theorem Z_compact_G {p : ℕ} {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefG p σ) (M : ℕ → MedG p σ)
    (hZ : ∀ n, (M n).InZG μ r R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Minf : MedG p σ, Minf.InZG μ r R ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, |(M (φ n)).q x - Minf.q x| ≤ ε := by
  obtain ⟨φ, hφ, F, hF, hl⟩ := limit_fun_G hσ r M hZ
  have hfin : Sem σ (F (p + 4)) 0 1 ≠ ⊤ := by
    have hlsc := Sem_lsc (σ := σ) (g := fun n => (M (φ n)).T.D (p + 4)) (G := F (p + 4))
      (fun n => (M (φ n)).T.cTop)
      (fun x hx => tendsto_of_unif fun ε hε => by
        obtain ⟨N, hN⟩ := hl (p + 4) le_rfl ε hε
        exact ⟨N, fun n hn => hN n hn x (Ioc_subset_Icc_self hx)⟩)
    have hb : ∀ n, Sem σ ((M (φ n)).T.D (p + 4)) 0 1 ≤
        ENNReal.ofReal (2 * R ^ 2 + 2 * r.nsq) := fun n => by
      rw [← ENNReal.ofReal_toReal (M (φ n)).T.fin]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (M (φ n)).T.sem_le
      have h2 : (M (φ n)).T.nsq ≤ 2 * (M (φ n)).dist2 r + 2 * r.nsq := (M (φ n)).nsq_le r
      have := (hZ (φ n)).dist
      linarith
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hlsc.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb)))
  obtain ⟨Minf, hD, -, lb⟩ := limit_med_G r (fun n => M (φ n)) (fun n => hZ (φ n)) hF hl hfin
  have hl' : ∀ j ≤ p + 4, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
      |(M (φ n)).T.D j x - Minf.T.D j x| ≤ ε := fun j hj ε hε => by
    obtain ⟨N, hN⟩ := hl j hj ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [hD j hj x hx]; exact hN n hn x hx
  refine ⟨φ, hφ, Minf, ⟨(hZ 0).hμ, lb,
    limit_dist_G r (fun n => M (φ n)) (fun n => hZ (φ n)) Minf hl'⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl' 0 (by omega) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have h := hN n hn x hx
  have a : (M (φ n)).T.D 0 x = (M (φ n)).q x := congrFun (M (φ n)).e0 x
  have b : Minf.T.D 0 x = Minf.q x := congrFun Minf.e0 x
  rw [a, b] at h
  exact h

theorem exists_minimizer_G {p : ℕ} {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefG p σ) {Md : MedG p σ}
    (hZd : Md.InZG μ r R) {y : ℝ → ℂ} {K δ : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) :
    ∃ M : MedG p σ, M.InZG μ r R ∧ ∀ M' : MedG p σ, M'.InZG μ r R →
      Yn K (fun k => Fdat M.q k - y k) ≤ Yn K (fun k => Fdat M'.q k - y k) := by
  have hμ := hZd.hμ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrG r R := ⟨_, rfl⟩
  have toZ : ∀ M : MedG p σ, M.InZG μ r R → M.InZ μ Q := fun M h => by
    rw [hQ]; exact MedG.InZG.toInZ M h
  have hzd := toZ Md hZd
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = (2 * Real.exp (Q / μ)) ^ 2 / μ := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have aξ : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have adm : ∀ M : MedG p σ, M.InZG μ r R → YAdm K (fun k => Fdat M.q k - y k) := fun M h => by
    have e : (fun k => Fdat M.q k - y k) =
        fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
    rw [e]; exact (YAdm_Fdiff hzd (toZ M h) K).sub aξ
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t | ∃ M : MedG p σ, M.InZG μ r R ∧
      t = Yn K (fun k => Fdat M.q k - y k)} := ⟨_, rfl⟩
  have hne : S.Nonempty := by rw [hS]; exact ⟨_, Md, hZd, rfl⟩
  have hbdd : BddBelow S := ⟨0, by
    rw [hS]; rintro t ⟨M, -, rfl⟩; exact Yn_nonneg K _⟩
  have hseq : ∀ n : ℕ, ∃ M : MedG p σ, M.InZG μ r R ∧
      Yn K (fun k => Fdat M.q k - y k) < sInf S + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨t, ht, hlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1))
    rw [hS] at ht
    obtain ⟨M, hM, rfl⟩ := ht
    exact ⟨M, hM, hlt⟩
  choose Mn hMn hJn using hseq
  obtain ⟨φ, hφ, Minf, hZinf, hconv⟩ := Z_compact_G hσ r Mn hMn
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

#print axioms PaperVerify.IM2.Z_compact_G
#print axioms PaperVerify.IM2.exists_minimizer_G
