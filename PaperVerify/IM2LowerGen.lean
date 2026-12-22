import PaperVerify.IM2RemLowerHs

/-! # `s > 4` — sharpness examples, general order of differentiability

Versions for `ContDiff ℝ n` of the derivative bounds for `a b cos(4K·)` and
`a b (1 + cos 2L·)`, and the class-independent part of the example of thm:bandlower. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma hasDerivAt_iter_n {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (j : ℕ) (hj : j < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv j (mod_cast hj)) x).hasDerivAt

lemma cont_iter_n {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (j : ℕ) (hj : j ≤ n) :
    Continuous (iteratedDeriv j f) := hf.continuous_iteratedDeriv j (mod_cast hj)

lemma exists_B_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ n b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B := by
  have hc : Continuous fun x => ∑ i ∈ Finset.range (n + 1), |iteratedDeriv i b x| :=
    continuous_finsetSum _ fun i hi =>
      (cont_iter_n hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun i hi x hx => ?_⟩
  have h1 := hC x hx
  have h2 : |iteratedDeriv i b x| ≤ ∑ i ∈ Finset.range (n + 1), |iteratedDeriv i b x| :=
    Finset.single_le_sum (f := fun i => |iteratedDeriv i b x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))
  exact (h2.trans ((le_abs_self _).trans h1)).trans (le_max_left _ _)

lemma iter_prod_le_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ n b) {B lam : ℝ} (hl : 1 ≤ lam) {x : ℝ}
    (hB : ∀ i ≤ n, |iteratedDeriv i b x| ≤ B) {j : ℕ} (hj : j ≤ n) :
    |iteratedDeriv j (fun y => b y * Real.cos (lam * y)) x| ≤ 2 ^ j * B * lam ^ j := by
  have hl0 : 0 ≤ lam := by linarith
  have hc : ContDiff ℝ n (fun y : ℝ => Real.cos (lam * y)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have h := norm_iteratedFDeriv_mul_le hb hc x (n := j) (mod_cast hj)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le n))
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i b x‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun y => Real.cos (lam * y)) x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B * lam ^ j) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := hB i (hi'.trans hj)
        have h2 : |iteratedDeriv (j - i) (fun y => Real.cos (lam * y)) x| ≤ lam ^ j := by
          rw [iteratedDeriv_comp_const_mul Real.contDiff_cos lam]
          show |lam ^ (j - i) * iteratedDeriv (j - i) Real.cos (lam * x)| ≤ lam ^ j
          rw [abs_mul, abs_of_nonneg (pow_nonneg hl0 _)]
          calc lam ^ (j - i) * |iteratedDeriv (j - i) Real.cos (lam * x)|
              ≤ lam ^ (j - i) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one _ _)
                  (pow_nonneg hl0 _)
            _ ≤ lam ^ j := by rw [mul_one]; exact pow_le_pow_right₀ hl (Nat.sub_le _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) hB0
    _ = 2 ^ j * B * lam ^ j := by
        rw [← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [this]; ring

lemma osc_contDiff_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ n b) (a K : ℝ) :
    ContDiff ℝ n (osc b a K) :=
  contDiff_const.mul (hb.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

lemma hfun_contDiff_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ n b) (a L : ℝ) :
    ContDiff ℝ n (hfun b a L) := by
  rw [hfun_eq]; exact (contDiff_const.mul hb).add (osc_contDiff_n hb a (L / 2))

lemma osc_iter_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ n b) {B a K : ℝ}
    (hB : ∀ i ≤ n, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B)
    (ha : 0 ≤ a) (hK : 1 ≤ K) {j : ℕ} (hj : j ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (osc b a K) x| ≤ a * (2 ^ j * B * (4 * K) ^ j) := by
  have e : iteratedDeriv j (osc b a K) x =
      a * iteratedDeriv j (fun y => b y * Real.cos (4 * K * y)) x :=
    iteratedDeriv_const_mul_field a (fun y => b y * Real.cos (4 * K * y))
  rw [e, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (iter_prod_le_n hb (lam := 4 * K) (by linarith) (fun i hi => hB i hi x hx) hj) ha

lemma hfun_iter_n {n : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ n b) {B a L : ℝ} (hB : ∀ i ≤ n, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B)
    (ha : 0 ≤ a) (hL : 2 ≤ L) {j : ℕ} (hj : j ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (hfun b a L) x| ≤ a * B * (1 + 2 ^ j * (2 * L) ^ j) := by
  have c1 : ContDiff ℝ j (fun y => a * b y) := (contDiff_const.mul hb).of_le (mod_cast hj)
  have c2 : ContDiff ℝ j (osc b a (L / 2)) := (osc_contDiff_n hb a (L / 2)).of_le (mod_cast hj)
  have e : iteratedDeriv j ((fun y => a * b y) + osc b a (L / 2)) x =
      iteratedDeriv j (fun y => a * b y) x + iteratedDeriv j (osc b a (L / 2)) x :=
    iteratedDeriv_add c1.contDiffAt c2.contDiffAt
  have e2 : iteratedDeriv j (fun y => a * b y) x = a * iteratedDeriv j b x :=
    iteratedDeriv_const_mul_field a b
  rw [hfun_eq, e, e2]
  have h1 := hB j hj x hx
  have h2 := osc_iter_n hb hB ha (K := L / 2) (by linarith) hj hx
  rw [show 4 * (L / 2) = 2 * L by ring] at h2
  calc |a * iteratedDeriv j b x + iteratedDeriv j (osc b a (L / 2)) x|
      ≤ |a * iteratedDeriv j b x| + |iteratedDeriv j (osc b a (L / 2)) x| := abs_add_le _ _
    _ ≤ a * B + a * (2 ^ j * B * (2 * L) ^ j) := by
        rw [abs_mul, abs_of_nonneg ha]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) h2
    _ = a * B * (1 + 2 ^ j * (2 * L) ^ j) := by ring

/-- the class-independent part of the example of thm:bandlower -/
theorem band_core {N M : Med} {μ Q : ℝ} (hZ : N.InZ μ Q) (hZ' : M.InZ μ Q)
    (hN : ∀ x, N.q x = 0) {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B)
    (hB1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B)
    (hB2 : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv 2 b x| ≤ B) {a K β : ℝ} (hq : M.q = osc b a K)
    (ha : 0 ≤ a) (hK : 1 ≤ K) (hβ : β = ∫ x in (0:ℝ)..1, b x ^ 2) (hKβ : B ^ 2 / (4 * K) ≤ β / 2) :
    a * Real.sqrt β / 2 ≤ L2d M N ∧
    (∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ a * B / (4 * K)) ∧
    (∀ k ∈ Ioc 0 K, ‖Fdat M.q k - Fdat (fun _ => 0) k‖ ≤
      K ^ 3 * (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (a * B) ^ 2 + a * B / (4 * K)) := by
  have hμ := hZ.hμ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have hK0 : 0 < K := by linarith
  have eN : N.q = fun _ => 0 := funext hN
  have hf : Continuous (osc b a K) := (osc_contDiff hb a K).continuous
  have hoB : ∀ x, |osc b a K x| ≤ a * B := fun x => by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · unfold osc
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      have h1 := hB x (Ioo_subset_Icc_self hx)
      have h2 := Real.abs_cos_le_one (4 * K * x)
      have : |b x| * |Real.cos (4 * K * x)| ≤ B * 1 := mul_le_mul h1 h2 (abs_nonneg _) hB0
      nlinarith
    · rw [osc_zero h0 a K x hx, abs_zero]; positivity
  have hDF : ∀ k ∈ Ioc 0 K, ‖DF (fun _ => 0) M.q k‖ ≤ a * B / (4 * K) := fun k hk => by
    rw [hq]; exact DF_osc_le hb h0 hB2 ha hK hk.1 hk.2
  refine ⟨?_, hDF, ?_⟩
  · show a * Real.sqrt β / 2 ≤ Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - N.q x) ^ 2)
    have e : ∫ x in (0:ℝ)..1, (M.q x - N.q x) ^ 2 = ∫ x in (0:ℝ)..1, osc b a K x ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by
        show (M.q x - N.q x) ^ 2 = osc b a K x ^ 2
        rw [hN x, hq, sub_zero]
    rw [e]
    have h := L2_osc_ge hb h0 hB hB1 a (lam := 4 * K) (by positivity)
    rw [← hβ] at h
    have h' : a ^ 2 / 2 * (β / 2) ≤ ∫ x in (0:ℝ)..1, osc b a K x ^ 2 := by
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hβ0 : 0 ≤ β := by
      rw [hβ]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have e2 : a * Real.sqrt β / 2 = Real.sqrt (a ^ 2 / 2 * (β / 2)) := by
      rw [show a ^ 2 / 2 * (β / 2) = (a / 2) ^ 2 * β by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
      ring
    rw [e2]
    exact Real.sqrt_le_sqrt h'
  · intro k hk
    have hrem := Rem_le_cubic hZ hZ' (k := k) hk.1.ne'
    have hhd : hd N M = osc b a K := by
      funext x; show M.q x - N.q x = osc b a K x; rw [hN x, hq, sub_zero]
    have hL1 : ∫ t in (0:ℝ)..1, |hd N M t| ≤ a * B := by
      rw [hhd]
      have := intervalIntegral.integral_mono_on zero_le_one (f := fun x => |osc b a K x|)
        (g := fun _ => a * B) (hf.abs.intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume)) (fun x _ => hoB x)
      simpa using this
    have hL0 : 0 ≤ ∫ t in (0:ℝ)..1, |hd N M t| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have hk3 : |k| ^ 3 ≤ K ^ 3 := by
      rw [abs_of_pos hk.1]; exact pow_le_pow_left₀ hk.1.le hk.2 3
    have hCr0 : 0 ≤ (Med.Ebar μ Q ^ 2 / μ) ^ 3 := by positivity
    have hrem2 : ‖Rem N M k‖ ≤ K ^ 3 * (Med.Ebar μ Q ^ 2 / μ) ^ 3 * (a * B) ^ 2 := by
      refine hrem.trans ?_
      have hsq : (∫ t in (0:ℝ)..1, |hd N M t|) ^ 2 ≤ (a * B) ^ 2 := pow_le_pow_left₀ hL0 hL1 2
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk3 hCr0) hsq (sq_nonneg _) (by positivity)
    have hsplit : Fdat M.q k - Fdat (fun _ => 0) k = Rem N M k + DF (fun _ => 0) M.q k := by
      have e1 : hd N M = M.q := by rw [hhd, hq]
      show _ = Fdat M.q k - Fdat N.q k - DF N.q (hd N M) k + DF (fun _ => 0) M.q k
      rw [e1, eN]; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hrem2 (hDF k hk))

end PaperVerify.IM2

#print axioms PaperVerify.IM2.band_core
#print axioms PaperVerify.IM2.hfun_iter_n
