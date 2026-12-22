import PaperVerify.IM2Interp1b
import PaperVerify.RLMH4

/-! # integer `s ≥ 4` with a weak top derivative — basic estimates

`WDer u g a b`: `u(y) - u(x) = ∫_x^y g` on `[a,b]` (the weak form of `u' = g`).  The second-order
estimate and the sup bound with this hypothesis in place of a pointwise derivative. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (ci ftc_abs L1_le)

/-- `u' = g` on `[a,b]` in integral form -/
def WDer (u g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → u y - u x = ∫ t in x..y, g t

/-- a pointwise derivative gives the integral form -/
lemma WDer.of_hasDerivAt {u g : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (g x) x) (hi : IntervalIntegrable g volume 0 1) :
    WDer u g 0 1 := fun x hx y hy hxy =>
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (hc.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => hd t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
    (hi.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
                     exact Icc_subset_Icc hx.1 hy.2))).symm

lemma sup_le_L1W {g g' : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : WDer g g' 0 1) (hi : IntervalIntegrable g' volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |g x| ≤ (∫ y in (0:ℝ)..1, |g y|) + ∫ y in (0:ℝ)..1, |g' y| := by
  have hia : IntervalIntegrable (fun y => |g' y|) volume 0 1 := hi.abs
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → |g b - g a| ≤ ∫ y in (0:ℝ)..1, |g' y| := by
    intro a b ha hab hb
    have hft := (hd a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩ hab).symm
    rw [← hft]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    exact intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun y => abs_nonneg _) hia
  have hpt : ∀ y ∈ Icc (0:ℝ) 1, |g x| ≤ |g y| + ∫ y in (0:ℝ)..1, |g' y| := by
    intro y hy
    rcases le_total y x with h | h
    · have := hsub hy.1 h hx.2
      have := abs_sub_abs_le_abs_sub (g x) (g y)
      linarith
    · have := hsub hx.1 h hy.2
      have := abs_sub_abs_le_abs_sub (g x) (g y)
      rw [abs_sub_comm] at this
      linarith
  have hgi : IntervalIntegrable (fun y => |g y|) volume 0 1 :=
    (hc.abs).intervalIntegrable_of_Icc zero_le_one
  have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (hgi.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hgi intervalIntegrable_const,
    intervalIntegral.integral_const] at this
  simpa using this

/-- **Sobolev embedding** `|g(x)| ≤ ‖g‖_{L²} + ‖g'‖_{L²}` on `[0,1]`. -/
lemma sup_leW {g g' : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : WDer g g' 0 1) (hi : IntervalIntegrable g' volume 0 1)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) volume 0 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |g x| ≤ Real.sqrt (∫ y in (0:ℝ)..1, g y ^ 2) + Real.sqrt (∫ y in (0:ℝ)..1, g' y ^ 2) := by
  refine (sup_le_L1W hc hd hi hx).trans (add_le_add ?_ (L1_le_L2 hi hi2))
  exact L1_le_L2 (hc.intervalIntegrable_of_Icc zero_le_one)
    ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)

/-- local second-order estimate on `[a,b]` -/
lemma local2W {u u1 u2 : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc0 : ContinuousOn u (Icc a b))
    (hc1 : ContinuousOn u1 (Icc a b)) (hi : IntervalIntegrable u2 volume a b)
    (hi2 : IntervalIntegrable (fun x => u2 x ^ 2) volume a b)
    (hd0 : ∀ x ∈ Ioo a b, HasDerivAt u (u1 x) x) (hd1 : WDer u1 u2 a b) :
    (b - a) ^ 2 * ∫ x in a..b, u1 x ^ 2 ≤
      72 * (∫ x in a..b, u x ^ 2) + 144 * (b - a) ^ 4 * ∫ x in a..b, u2 x ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = b - a := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 < ε := by rw [hε]; exact sub_pos.2 hab
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ y in a..b, |u2 y| := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∫ y in a..b, u y ^ 2 := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : ℝ, U2 = ∫ y in a..b, u2 y ^ 2 := ⟨_, rfl⟩
  rw [← hX, ← hU2]
  have hV0 : 0 ≤ V := by
    rw [hV]; exact intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _
  have hU20 : 0 ≤ U2 := by
    rw [hU2]; exact intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hVsq : V ^ 2 ≤ ε * U2 := by
    have hsq' : IntervalIntegrable (fun x => u2 x * u2 x) volume a b := by
      simpa only [sq] using hi2
    have h := PaperVerify.Interp.cs_interval (f := fun x => |u2 x|) (g := fun _ => (1:ℝ)) hab.le
      (by simpa only [abs_mul_abs_self] using hsq') intervalIntegrable_const
      (by simpa only [mul_one] using hi.abs)
    simp only [mul_one, abs_mul_abs_self, intervalIntegral.integral_const, smul_eq_mul] at h
    have e : ∫ x in a..b, u2 x * u2 x = U2 := by
      rw [hU2]; exact intervalIntegral.integral_congr fun x _ => by ring
    rw [e, ← hV, ← hε] at h
    linarith
  have hVa : ∀ t ∈ Icc a b, |u1 t - u1 a| ≤ V := fun t ht => by
    have ftc := (hd1 a (left_mem_Icc.2 hab.le) t ht ht.1).symm
    rw [← ftc, hV]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun y => abs_nonneg _) hi.abs
  have hVV : ∀ x ∈ Icc a b, ∀ t ∈ Icc a b, |u1 t - u1 x| ≤ 2 * V := fun x hx t ht => by
    have h1 := abs_le.1 (hVa t ht)
    have h2 := abs_le.1 (hVa x hx)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hpt : ∀ x ∈ Icc a b, u1 x ^ 2 * (ε ^ 3 / 12) ≤
      3 * X + 3 * ε * u x ^ 2 + 12 * V ^ 2 * ε ^ 3 := by
    intro x hx
    have htay : ∀ y ∈ Icc a b, u1 x ^ 2 * (y - x) ^ 2 ≤
        3 * u y ^ 2 + (3 * u x ^ 2 + 12 * V ^ 2 * ε ^ 2) := by
      intro y hy
      have hl := lip_ab (f := fun t => u t - u1 x * t) (f' := fun t => u1 t - u1 x)
        (hc0.sub (continuousOn_const.mul continuousOn_id))
        (fun t ht => (hd0 t ht).sub ((hasDerivAt_id t).const_mul (u1 x) |>.congr_deriv (by ring)))
        (hc1.sub continuousOn_const) (C := 2 * V) (fun t ht => hVV x hx t ht) x hx y hy
      have hyx : |y - x| ≤ ε := by
        rw [abs_le, hε]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have h1 : |u y - u1 x * y - (u x - u1 x * x)| ≤ 2 * V * ε :=
        hl.trans (mul_le_mul_of_nonneg_left hyx (by positivity))
      have h2 := abs_le.1 h1
      have key : |u1 x * (y - x)| ≤ |u y| + |u x| + 2 * V * ε := by
        rw [abs_le]
        have := le_abs_self (u y); have := neg_abs_le (u y)
        have := le_abs_self (u x); have := neg_abs_le (u x)
        constructor <;> linarith [h2.1, h2.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) key 2
      rw [sq_abs, mul_pow] at hsq
      have : (|u y| + |u x| + 2 * V * ε) ^ 2 ≤ 3 * (|u y| ^ 2 + |u x| ^ 2 + (2 * V * ε) ^ 2) := by
        nlinarith [sq_nonneg (|u y| - |u x|), sq_nonneg (|u y| - 2 * V * ε),
          sq_nonneg (|u x| - 2 * V * ε)]
      rw [sq_abs, sq_abs] at this
      nlinarith
    have i1 : IntervalIntegrable (fun y => u1 x ^ 2 * (y - x) ^ 2) volume a b :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y => 3 * u y ^ 2 + (3 * u x ^ 2 + 12 * V ^ 2 * ε ^ 2))
        volume a b :=
      ci hab.le ((continuousOn_const.mul (hc0.pow 2)).add continuousOn_const)
    have j1 : IntervalIntegrable (fun y => 3 * u y ^ 2) volume a b :=
      ci hab.le (continuousOn_const.mul (hc0.pow 2))
    have j2 : IntervalIntegrable (fun _ : ℝ => 3 * u x ^ 2 + 12 * V ^ 2 * ε ^ 2) volume a b :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on hab.le i1 i2 htay
    rw [intervalIntegral.integral_const_mul, int_sq_shift, intervalIntegral.integral_add j1 j2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, ← hε,
      ← hX] at hm
    have hp : 0 ≤ b - x := by linarith [hx.2]
    have hq : 0 ≤ x - a := by linarith [hx.1]
    have hcube : ε ^ 3 / 12 ≤ ((b - x) ^ 3 - (a - x) ^ 3) / 3 := by
      have e : ε = (b - x) + (x - a) := by rw [hε]; ring
      have e2 : (a - x) ^ 3 = -(x - a) ^ 3 := by ring
      rw [e, e2]
      nlinarith [mul_nonneg (add_nonneg hp hq) (sq_nonneg ((b - x) - (x - a)))]
    have := mul_le_mul_of_nonneg_left hcube (sq_nonneg (u1 x))
    nlinarith
  have k1 : IntervalIntegrable (fun x => u1 x ^ 2 * (ε ^ 3 / 12)) volume a b :=
    ci hab.le ((hc1.pow 2).mul continuousOn_const)
  have k2 : IntervalIntegrable (fun x => 3 * X + 3 * ε * u x ^ 2 + 12 * V ^ 2 * ε ^ 3)
      volume a b :=
    ci hab.le ((continuousOn_const.add (continuousOn_const.mul (hc0.pow 2))).add
      continuousOn_const)
  have l1 : IntervalIntegrable (fun _ : ℝ => 3 * X) volume a b := intervalIntegrable_const
  have l2 : IntervalIntegrable (fun x => 3 * ε * u x ^ 2) volume a b :=
    ci hab.le (continuousOn_const.mul (hc0.pow 2))
  have l3 : IntervalIntegrable (fun _ : ℝ => 12 * V ^ 2 * ε ^ 3) volume a b :=
    intervalIntegrable_const
  have hM := intervalIntegral.integral_mono_on hab.le k1 k2 hpt
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (l1.add l2) l3,
    intervalIntegral.integral_add l1 l2, intervalIntegral.integral_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    smul_eq_mul, ← hε, ← hX] at hM
  obtain ⟨I1, hI1⟩ : ∃ I1 : ℝ, I1 = ∫ x in a..b, u1 x ^ 2 := ⟨_, rfl⟩
  rw [← hI1] at hM ⊢
  have hV2 : 12 * V ^ 2 * ε ^ 3 ≤ 12 * (ε * U2) * ε ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVsq (by norm_num)) (by positivity)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ε / 12)
  calc ε / 12 * (ε ^ 2 * I1) = I1 * (ε ^ 3 / 12) := by ring
    _ ≤ ε * (3 * X) + 3 * ε * X + ε * (12 * V ^ 2 * ε ^ 3) := hM
    _ ≤ ε / 12 * (72 * X + 144 * ε ^ 4 * U2) := by nlinarith

lemma local2_kW {u u1 u2 : ℝ → ℝ} (hc0 : ContinuousOn u (Icc 0 1))
    (hc1 : ContinuousOn u1 (Icc 0 1)) (hi : IntervalIntegrable u2 volume 0 1)
    (hi2 : IntervalIntegrable (fun x => u2 x ^ 2) volume 0 1)
    (hd0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (u1 x) x)
    (hd1 : WDer u1 u2 0 1) {N : ℕ} (hN : 0 < N) {k : ℕ}
    (hk : k < N) :
    ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u1 x ^ 2 ≤
      72 * (N:ℝ) ^ 2 * (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) +
        144 / (N:ℝ) ^ 2 * ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u2 x ^ 2 := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨hlt, hs⟩ := part_sub hN hk
  have hIoo : ∀ x ∈ Ioo ((k:ℝ) / N) (((k:ℝ) + 1) / N), x ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨lt_of_le_of_lt (hs (left_mem_Icc.2 hlt.le)).1 hx.1,
      lt_of_lt_of_le hx.2 (hs (right_mem_Icc.2 hlt.le)).2⟩
  have hsu : uIcc ((k:ℝ) / N) (((k:ℝ) + 1) / N) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hlt.le, uIcc_of_le zero_le_one]; exact hs
  have h := local2W hlt (hc0.mono hs) (hc1.mono hs) (hi.mono_set hsu) (hi2.mono_set hsu)
    (fun x hx => hd0 x (hIoo x hx)) (fun x hx y hy hxy => hd1 x (hs hx) y (hs hy) hxy)
  have hlen : ((k:ℝ) + 1) / N - (k:ℝ) / N = 1 / N := by field_simp; ring
  rw [hlen] at h
  generalize (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u1 x ^ 2) = I1 at h ⊢
  generalize (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) = I0 at h ⊢
  generalize (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u2 x ^ 2) = I2 at h ⊢
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))
  have e1 : (N:ℝ) ^ 2 * ((1 / (N:ℝ)) ^ 2 * I1) = I1 := by field_simp
  have e2 : (N:ℝ) ^ 2 * (72 * I0 + 144 * (1 / (N:ℝ)) ^ 4 * I2) =
      72 * (N:ℝ) ^ 2 * I0 + 144 / (N:ℝ) ^ 2 * I2 := by field_simp
  rw [e1, e2] at this
  exact this

/-- the second-order estimate on `N` subintervals, `u'' ∈ L²` -/
theorem order2_NW {u u1 u2 : ℝ → ℝ} (hc0 : ContinuousOn u (Icc 0 1))
    (hc1 : ContinuousOn u1 (Icc 0 1)) (hi : IntervalIntegrable u2 volume 0 1)
    (hi2 : IntervalIntegrable (fun x => u2 x ^ 2) volume 0 1)
    (hd0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (u1 x) x)
    (hd1 : WDer u1 u2 0 1) (N : ℕ) (hN : 0 < N) :
    ∫ x in (0:ℝ)..1, u1 x ^ 2 ≤ 72 * (N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, u x ^ 2) +
      144 / (N:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, u2 x ^ 2 := by
  have psq' : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → ContinuousOn (fun x => f x ^ 2) (Icc 0 1) :=
    fun hf => by simp only [sq]; exact hf.mul hf
  have s1 := sum_parts (f := fun x => u1 x ^ 2) (psq' hc1) hN
  have s0 := sum_parts (f := fun x => u x ^ 2) (psq' hc0) hN
  have s2 := sum_partsL hi2 hN
  calc ∫ x in (0:ℝ)..1, u1 x ^ 2
      = ∑ k ∈ Finset.range N, ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u1 x ^ 2 := s1.symm
    _ ≤ ∑ k ∈ Finset.range N,
          (72 * (N:ℝ) ^ 2 * (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) +
            144 / (N:ℝ) ^ 2 * ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u2 x ^ 2) :=
        Finset.sum_le_sum fun k hk =>
          local2_kW hc0 hc1 hi hi2 hd0 hd1 hN (Finset.mem_range.1 hk)
    _ = 72 * (N:ℝ) ^ 2 * (∑ k ∈ Finset.range N, ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) +
          144 / (N:ℝ) ^ 2 *
            ∑ k ∈ Finset.range N, ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u2 x ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [s0, s2]

end PaperVerify.IM2

#print axioms PaperVerify.IM2.order2_NW
#print axioms PaperVerify.IM2.sup_leW
