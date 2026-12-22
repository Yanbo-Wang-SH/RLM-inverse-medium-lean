import PaperVerify.IM2LimitD
import PaperVerify.IM2Consistent

/-! # cor:consistent — existence of a minimizer (`s = 3 + σ`)

`‖F_K(q) - y‖_{Y_K}` attains its minimum over `Z`: `Z` is sequentially compact for uniform
convergence on `[0,1]` (`Z_compact_Hs`) and `F_K` is Lipschitz from `L¹` to `Y_K` on `Z`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

theorem exists_minimizer_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (r : RefS σ) {Md : MedHs σ}
    (hZd : Md.InZHs μ r R) {y : ℝ → ℂ} {K δ : ℝ} (hy : Measurable y)
    (hnoise : ∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) :
    ∃ M : MedHs σ, M.InZHs μ r R ∧ ∀ M' : MedHs σ, M'.InZHs μ r R →
      Yn K (fun k => Fdat M.q k - y k) ≤ Yn K (fun k => Fdat M'.q k - y k) := by
  have hμ := hZd.hμ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = QrS r R := ⟨_, rfl⟩
  have toZ : ∀ M : MedHs σ, M.InZHs μ r R → M.InZ μ Q := fun M h => by
    rw [hQ]; exact MedHs.InZHs.toInZ M hσ h
  have hzd := toZ Md hZd
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = (2 * Real.exp (Q / μ)) ^ 2 / μ := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have aξ : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have adm : ∀ M : MedHs σ, M.InZHs μ r R → YAdm K (fun k => Fdat M.q k - y k) := fun M h => by
    have e : (fun k => Fdat M.q k - y k) =
        fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
    rw [e]; exact (YAdm_Fdiff hzd (toZ M h) K).sub aξ
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t | ∃ M : MedHs σ, M.InZHs μ r R ∧
      t = Yn K (fun k => Fdat M.q k - y k)} := ⟨_, rfl⟩
  have hne : S.Nonempty := by rw [hS]; exact ⟨_, Md, hZd, rfl⟩
  have hbdd : BddBelow S := ⟨0, by
    rw [hS]; rintro t ⟨M, -, rfl⟩; exact Yn_nonneg K _⟩
  have hseq : ∀ n : ℕ, ∃ M : MedHs σ, M.InZHs μ r R ∧
      Yn K (fun k => Fdat M.q k - y k) < sInf S + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨t, ht, hlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1))
    rw [hS] at ht
    obtain ⟨M, hM, rfl⟩ := ht
    exact ⟨M, hM, hlt⟩
  choose Mn hMn hJn using hseq
  obtain ⟨φ, hφ, Minf, hZinf, hconv⟩ := Z_compact_Hs hσ r Mn hMn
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

#print axioms PaperVerify.IM2.exists_minimizer_Hs
