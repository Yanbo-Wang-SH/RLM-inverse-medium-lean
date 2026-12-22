import PaperVerify.IM2Convex
import PaperVerify.IM2Compact

/-! # tools for passing to the limit in the class `Z`

* `Sem_lsc`: lower semicontinuity of the Slobodeckij seminorm under pointwise convergence (Fatou);
* `lip_of_deriv`, `int_approx`, `eq_of_approx`, `q1_ends`;
* `unif_subseq4`: a common uniformly convergent subsequence for four sequences. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

theorem Sem_lsc {σ : ℝ} {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ n, Continuous (g n))
    (hlim : ∀ x ∈ Ioc (0:ℝ) 1, Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    Sem σ G 0 1 ≤ liminf (fun n => Sem σ (g n) 0 1) atTop := by
  have hk : ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1,
      Tendsto (fun n => ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop
        (𝓝 (ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ)))) := fun x hx y hy =>
    (ENNReal.continuous_ofReal.tendsto _).comp ((((hlim x hx).sub (hlim y hy)).pow 2).div_const _)
  have hinner : ∀ x ∈ Ioc (0:ℝ) 1,
      ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ)) ≤
        liminf (fun n => ∫⁻ y in Ioc (0:ℝ) 1,
          ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop := fun x hx =>
    calc ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ))
        ≤ ∫⁻ y in Ioc (0:ℝ) 1, liminf (fun n =>
            ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop :=
          setLIntegral_mono' measurableSet_Ioc fun y hy => le_of_eq (hk x hx y hy).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le fun n => sem_my (hg n) σ x
  unfold Sem
  calc ∫⁻ x in Ioc (0:ℝ) 1, ∫⁻ y in Ioc (0:ℝ) 1,
        ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ))
      ≤ ∫⁻ x in Ioc (0:ℝ) 1, liminf (fun n => ∫⁻ y in Ioc (0:ℝ) 1,
          ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop :=
        setLIntegral_mono' measurableSet_Ioc hinner
    _ ≤ _ := lintegral_liminf_le fun n => sem_mi (hg n) σ 0 1

lemma eq_of_approx {a b : ℝ} (h : ∀ ε > 0, |a - b| ≤ ε) : a = b := by
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have := h (|a - b| / 2) (by positivity)
  linarith

/-- a function with bounded derivative on `(0,1)` is Lipschitz on `[0,1]` -/
lemma lip_of_deriv {f f' : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' x) x) (hc' : ContinuousOn f' (Icc 0 1))
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f' x| ≤ C) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ C * |x - y| ^ (1:ℝ) := by
  have key : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → |f y - f x| ≤ C * (y - x) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 hy.2
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hc.mono hsub)
      (fun t ht => hd t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
      ((hc'.mono hsub).intervalIntegrable_of_Icc hxy)
    rw [← ftc]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := C)
      (f := f') (fun t ht => by
        rw [uIoc_of_le hxy] at ht
        exact hb t (hsub (Ioc_subset_Icc_self ht)))
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at this
  intro x hx y hy
  rw [Real.rpow_one]
  rcases le_total x y with h | h
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h)]
    exact key x hx y hy h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key y hy x hx h

/-- uniform convergence on `[0,1]` passes to the integrals `∫₀ˣ` -/
lemma int_approx {g G : ℝ → ℝ} {ε x : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hG : ContinuousOn G (Icc 0 1)) (hx : x ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |g t - G t| ≤ ε) :
    |(∫ t in (0:ℝ)..x, g t) - ∫ t in (0:ℝ)..x, G t| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 (left_mem_Icc.2 zero_le_one))
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  rw [← intervalIntegral.integral_sub ((hg.mono hsub).intervalIntegrable_of_Icc hx.1)
    ((hG.mono hsub).intervalIntegrable_of_Icc hx.1)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := x) (C := ε)
    (f := fun t => g t - G t) (fun t ht => by
      rw [uIoc_of_le hx.1] at ht
      exact h t (hsub (Ioc_subset_Icc_self ht)))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at this
  nlinarith [hx.2]

/-- `q'` vanishes at the endpoints -/
lemma q1_ends (M : Med) : M.q1 0 = 0 ∧ M.q1 1 = 0 := by
  have hcl : IsClosed {x | M.q1 x = 0} := isClosed_eq M.hc1 continuous_const
  have hneg : ∀ x ∈ Iio (0:ℝ), M.q1 x = 0 := fun x hx => by
    have ev : M.q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show x < 0 from hx)] with y hy
      exact M.h0 y (fun h => by linarith [h.1, (show y < 0 from hy)])
    have h1 := (M.hd x).congr_of_eventuallyEq ev.symm
    exact h1.unique (hasDerivAt_const x 0)
  have hpos : ∀ x ∈ Ioi (1:ℝ), M.q1 x = 0 := fun x hx => by
    have ev : M.q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show 1 < x from hx)] with y hy
      exact M.h0 y (fun h => by linarith [h.2, (show 1 < y from hy)])
    have h1 := (M.hd x).congr_of_eventuallyEq ev.symm
    exact h1.unique (hasDerivAt_const x 0)
  refine ⟨?_, ?_⟩
  · have h := hcl.closure_subset_iff.2 hneg
    exact h (by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl)
  · have h := hcl.closure_subset_iff.2 hpos
    exact h (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)

/-- a common uniformly convergent subsequence for four sequences -/
theorem unif_subseq4 {f0 f1 f2 f3 : ℕ → ℝ → ℝ} {Cb C α : ℝ} (hα : 0 < α)
    (hc : ∀ n, Continuous (f0 n) ∧ Continuous (f1 n) ∧ Continuous (f2 n) ∧ Continuous (f3 n))
    (hb : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |f0 n x| ≤ Cb ∧ |f1 n x| ≤ Cb ∧ |f2 n x| ≤ Cb ∧ |f3 n x| ≤ Cb)
    (h0 : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f0 n x - f0 n y| ≤ C * |x - y| ^ (1:ℝ))
    (h1 : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f1 n x - f1 n y| ≤ C * |x - y| ^ (1:ℝ))
    (h2 : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f2 n x - f2 n y| ≤ C * |x - y| ^ (1:ℝ))
    (h3 : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f3 n x - f3 n y| ≤ C * |x - y| ^ α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F0 F1 F2 F3 : ℝ → ℝ,
      (Continuous F0 ∧ Continuous F1 ∧ Continuous F2 ∧ Continuous F3) ∧
      (∀ x, x ≤ 0 → F1 x = F1 0) ∧ (∀ x, 1 ≤ x → F1 x = F1 1) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1,
        |f0 (φ n) x - F0 x| ≤ ε ∧ |f1 (φ n) x - F1 x| ≤ ε ∧ |f2 (φ n) x - F2 x| ≤ ε ∧
          |f3 (φ n) x - F3 x| ≤ ε := by
  obtain ⟨p0, hp0, F0, c0, -, -, l0⟩ := unif_subseq one_pos (fun n => (hc n).1)
    (fun n x hx => (hb n x hx).1) h0
  obtain ⟨p1, hp1, F1, c1, e1, e1', l1⟩ := unif_subseq (f := fun n => f1 (p0 n)) one_pos
    (fun n => (hc _).2.1) (fun n x hx => (hb _ x hx).2.1) (fun n => h1 _)
  obtain ⟨p2, hp2, F2, c2, -, -, l2⟩ := unif_subseq (f := fun n => f2 (p0 (p1 n))) one_pos
    (fun n => (hc _).2.2.1) (fun n x hx => (hb _ x hx).2.2.1) (fun n => h2 _)
  obtain ⟨p3, hp3, F3, c3, -, -, l3⟩ := unif_subseq (f := fun n => f3 (p0 (p1 (p2 n)))) hα
    (fun n => (hc _).2.2.2) (fun n x hx => (hb _ x hx).2.2.2) (fun n => h3 _)
  refine ⟨fun n => p0 (p1 (p2 (p3 n))), fun a b hab => hp0 (hp1 (hp2 (hp3 hab))),
    F0, F1, F2, F3, ⟨c0, c1, c2, c3⟩, e1, e1', fun ε hε => ?_⟩
  obtain ⟨N0, hN0⟩ := l0 ε hε
  obtain ⟨N1, hN1⟩ := l1 ε hε
  obtain ⟨N2, hN2⟩ := l2 ε hε
  obtain ⟨N3, hN3⟩ := l3 ε hε
  refine ⟨max (max N0 N1) (max N2 N3), fun n hn x hx => ?_⟩
  have i3 : n ≤ p3 n := hp3.id_le n
  have i2 : p3 n ≤ p2 (p3 n) := hp2.id_le _
  have i1 : p2 (p3 n) ≤ p1 (p2 (p3 n)) := hp1.id_le _
  have a0 : N0 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have a1 : N1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have a2 : N2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have a3 : N3 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  exact ⟨hN0 _ (by omega) x hx, hN1 _ (by omega) x hx, hN2 _ (by omega) x hx, hN3 n a3 x hx⟩

end PaperVerify.IM2

#print axioms PaperVerify.IM2.Sem_lsc
#print axioms PaperVerify.IM2.unif_subseq4
