import PaperVerify.IM2RemLow3
import PaperVerify.IM2BandLowerHs

/-! # thm:remlower — pointwise lower bound for the remainder and the final
contradiction (generic parts) -/

open MeasureTheory Set Filter Topology
open Complex (I)

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma exists_bump' : ∃ b : ℝ → ℝ, ContDiff ℝ 4 b ∧ (∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) ∧
    0 < ∫ x in (0:ℝ)..1, b x := by
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, fun t ht => ?_, ?_⟩
  · apply f.zero_of_le_dist
    show (1/2:ℝ) ≤ dist t (1/2)
    rw [Real.dist_eq]
    by_contra hlt
    push_neg at hlt
    rw [abs_lt] at hlt
    exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (f.continuous.intervalIntegrable 0 1) (fun x hx => ?_) zero_lt_one
    exact f.pos_of_mem_ball (by
      show dist x (1/2) < 1/2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])

section hf

variable {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b)

lemma hfun_eq (b : ℝ → ℝ) (a L : ℝ) : hfun b a L = (fun y => a * b y) + osc b a (L / 2) := by
  funext y
  show a * (b y * (1 + Real.cos (2 * L * y))) = a * b y + a * (b y * Real.cos (4 * (L / 2) * y))
  rw [show 4 * (L / 2) * y = 2 * L * y by ring]; ring

include hb in
lemma hfun_contDiff (a L : ℝ) : ContDiff ℝ 4 (hfun b a L) := by
  rw [hfun_eq]; exact (contDiff_const.mul hb).add (osc_contDiff hb a (L / 2))

lemma hfun_zero (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) (a L : ℝ) :
    ∀ t, t ∉ Ioo (0:ℝ) 1 → hfun b a L t = 0 := fun t ht => by simp [hfun, h0 t ht]

lemma hfun_abs_le {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B) {a L : ℝ} (ha : 0 ≤ a) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : |hfun b a L x| ≤ 2 * a * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  unfold hfun
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  have h1 := hB x hx
  have h2 : |1 + Real.cos (2 * L * x)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (2 * L * x), Real.cos_le_one (2 * L * x)]
  have := mul_le_mul h1 h2 (abs_nonneg _) hB0
  nlinarith

include hb in
lemma hfun_iter_le {B a L : ℝ} (hB : ∀ i ≤ 4, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv i b x| ≤ B)
    (ha : 0 ≤ a) (hL : 2 ≤ L) {j : ℕ} (hj : j ≤ 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j (hfun b a L) x| ≤ a * B * (1 + 2 ^ j * (2 * L) ^ j) := by
  have c1 : ContDiff ℝ j (fun y => a * b y) := (contDiff_const.mul hb).of_le (mod_cast hj)
  have c2 : ContDiff ℝ j (osc b a (L / 2)) := (osc_contDiff hb a (L / 2)).of_le (mod_cast hj)
  have e : iteratedDeriv j ((fun y => a * b y) + osc b a (L / 2)) x =
      iteratedDeriv j (fun y => a * b y) x + iteratedDeriv j (osc b a (L / 2)) x :=
    iteratedDeriv_add c1.contDiffAt c2.contDiffAt
  have e2 : iteratedDeriv j (fun y => a * b y) x = a * iteratedDeriv j b x :=
    iteratedDeriv_const_mul_field a b
  rw [hfun_eq, e, e2]
  have h1 := hB j hj x hx
  have h2 := osc_iter_le' hb hB ha (K := L / 2) (by linarith) hj hx
  rw [show 4 * (L / 2) = 2 * L by ring] at h2
  calc |a * iteratedDeriv j b x + iteratedDeriv j (osc b a (L / 2)) x|
      ≤ |a * iteratedDeriv j b x| + |iteratedDeriv j (osc b a (L / 2)) x| := abs_add_le _ _
    _ ≤ a * B + a * (2 ^ j * B * (2 * L) ^ j) := by
        rw [abs_mul, abs_of_nonneg ha]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) h2
    _ = a * B * (1 + 2 ^ j * (2 * L) ^ j) := by ring

end hf

/-- pointwise lower bound for the remainder near the resonance `k ≈ L` -/
theorem rem_lower_pt {N M : Med} {μ Q : ℝ} (hZ : N.InZ μ Q) (hZ' : M.InZ μ Q)
    (hN : ∀ x, N.q x = 0) {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b)
    (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0) {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B)
    (hB1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B) {a L k β₁ τ : ℝ} (hq : M.q = hfun b a L)
    (ha : 0 ≤ a) (hL : 2 ≤ L) (hkL : |k - L| ≤ 1) (hβ : β₁ = ∫ x in (0:ℝ)..1, b x)
    (hd : 48 * B ^ 2 * |k - L| ≤ β₁ ^ 2) (hLbig : 400 * B ^ 2 ≤ β₁ ^ 2 * L) (hτ1 : τ ≤ 1)
    (hτ : L ^ 3 * a ≤ τ)
    (hD : 32 * (Med.Ebar μ Q ^ 2 / μ) ^ 2 * B ^ 2 *
      (16 * (Med.Ebar μ Q ^ 2 / μ) ^ 2 * B ^ 2 + 4 * B) * τ ≤ β₁ ^ 2 / 32) :
    L ^ 2 * a ^ 2 * β₁ ^ 2 / 128 ≤ ‖Rem N M k‖ := by
  have hμ := hZ.hμ
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = Med.Ebar μ Q ^ 2 / μ := ⟨_, rfl⟩
  rw [← hCr] at hD
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have hL0 : 0 < L := by linarith
  have hk1 := abs_le.1 hkL
  have hkl : L / 2 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hk2 : k ≤ 2 * L := by linarith
  have hH : ∀ x ∈ Icc (0:ℝ) 1, |M.q x| ≤ 2 * a * B := fun x hx => by
    rw [hq]; exact hfun_abs_le hB ha hx
  have hL1 : ∫ t in (0:ℝ)..1, |M.q t - N.q t| ≤ 2 * a * B := by
    have := intervalIntegral.integral_mono_on zero_le_one (f := fun t => |M.q t - N.q t|)
      (g := fun _ => 2 * a * B) ((M.qc.sub N.qc).abs.intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume)) (fun x hx => by
        show |M.q x - N.q x| ≤ 2 * a * B
        rw [hN x, sub_zero]; exact hH x hx)
    simpa using this
  have hU : ∀ x ∈ Icc (0:ℝ) 1, ‖udiff N.q M.q k x‖ ≤ k * Cr * (2 * a * B) := fun x hx => by
    have := udiff_le_L1 hZ hZ' hk0.ne' hx
    rw [abs_of_pos hk0, ← hCr] at this
    exact this.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
  have happ := rem_approx hZ hZ' hN hk0 hU hH
  have hX := X_lower hb h0 hB hB1 ha (by linarith : 1 ≤ L) hkl hβ hd hLbig
  rw [← hq] at hX
  obtain ⟨X, hXd⟩ : ∃ X : ℂ, X = Wf M.q k 0 * Wf M.q k 0 -
      2 * ∫ t in (0:ℝ)..1, Wf M.q k t * (M.q t : ℂ) := ⟨_, rfl⟩
  rw [← hXd] at happ hX
  have hn : ‖-((k : ℂ) ^ 2 / 2) * X‖ = k ^ 2 / 2 * ‖X‖ := by
    rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this]
  have tri : ‖-((k : ℂ) ^ 2 / 2) * X‖ ≤ ‖Rem N M k‖ + ‖Rem N M k - -((k : ℂ) ^ 2 / 2) * X‖ := by
    have := norm_sub_le (Rem N M k) (Rem N M k - -((k : ℂ) ^ 2 / 2) * X)
    rwa [sub_sub_cancel] at this
  rw [hn] at tri
  -- the error term
  obtain ⟨U, hUd⟩ : ∃ U : ℝ, U = k * Cr * (2 * a * B) := ⟨_, rfl⟩
  rw [← hUd] at happ
  have hU0 : 0 ≤ U := by rw [hUd]; positivity
  obtain ⟨U1, hU1⟩ : ∃ U1 : ℝ, U1 = 4 * Cr * B * (L * a) := ⟨_, rfl⟩
  have hUU : U ≤ U1 := by
    rw [hUd, hU1]
    have : k * Cr * (2 * a * B) ≤ 2 * L * Cr * (2 * a * B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk2 hCr0) (by positivity)
    linarith
  have hU10 : 0 ≤ U1 := hU0.trans hUU
  have hP0 : 0 ≤ L ^ 3 * a := by positivity
  have hτ0 : 0 ≤ τ := hP0.trans hτ
  have h5 : L ^ 5 * a ^ 2 ≤ τ := by
    have h6 : L ^ 5 * a ^ 2 ≤ (L ^ 3 * a) ^ 2 := by
      have : L ^ 5 * a ^ 2 ≤ L ^ 6 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (sq_nonneg a)
      nlinarith
    have h7 : (L ^ 3 * a) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hP0 hτ 2
    nlinarith
  have herr : k * (U ^ 4 + 2 * (2 * a * B) * U ^ 2) ≤ a ^ 2 * (β₁ ^ 2 / 32) := by
    have e1 : U ^ 2 ≤ U1 ^ 2 := pow_le_pow_left₀ hU0 hUU 2
    have e2 : U ^ 4 ≤ U1 ^ 4 := pow_le_pow_left₀ hU0 hUU 4
    have hab : 0 ≤ 2 * (2 * a * B) := by positivity
    have e3 : U ^ 4 + 2 * (2 * a * B) * U ^ 2 ≤ U1 ^ 4 + 2 * (2 * a * B) * U1 ^ 2 :=
      add_le_add e2 (mul_le_mul_of_nonneg_left e1 hab)
    have e4 : 0 ≤ U1 ^ 4 + 2 * (2 * a * B) * U1 ^ 2 := by positivity
    have e5 : k * (U ^ 4 + 2 * (2 * a * B) * U ^ 2) ≤
        2 * L * (U1 ^ 4 + 2 * (2 * a * B) * U1 ^ 2) :=
      mul_le_mul hk2 e3 (by positivity) (by positivity)
    have e6 : 2 * L * (U1 ^ 4 + 2 * (2 * a * B) * U1 ^ 2) =
        a ^ 2 * (32 * Cr ^ 2 * B ^ 2 * (16 * Cr ^ 2 * B ^ 2 * (L ^ 5 * a ^ 2) +
          4 * B * (L ^ 3 * a))) := by rw [hU1]; ring
    have e7 : 16 * Cr ^ 2 * B ^ 2 * (L ^ 5 * a ^ 2) + 4 * B * (L ^ 3 * a) ≤
        (16 * Cr ^ 2 * B ^ 2 + 4 * B) * τ := by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 16 * Cr ^ 2 * B ^ 2)
      have := mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ 4 * B)
      linarith
    have e8 : 32 * Cr ^ 2 * B ^ 2 * (16 * Cr ^ 2 * B ^ 2 * (L ^ 5 * a ^ 2) +
        4 * B * (L ^ 3 * a)) ≤ β₁ ^ 2 / 32 := by
      have := mul_le_mul_of_nonneg_left e7 (by positivity : 0 ≤ 32 * Cr ^ 2 * B ^ 2)
      linarith
    rw [e6] at e5
    exact e5.trans (mul_le_mul_of_nonneg_left e8 (sq_nonneg a))
  have herr2 : k ^ 3 * (U ^ 4 + 2 * (2 * a * B) * U ^ 2) ≤ k ^ 2 * (a ^ 2 * (β₁ ^ 2 / 32)) := by
    have := mul_le_mul_of_nonneg_left herr (sq_nonneg k)
    calc k ^ 3 * (U ^ 4 + 2 * (2 * a * B) * U ^ 2)
        = k ^ 2 * (k * (U ^ 4 + 2 * (2 * a * B) * U ^ 2)) := by ring
      _ ≤ _ := this
  have hmain : k ^ 2 / 2 * (a ^ 2 * (β₁ ^ 2 / 8)) ≤ k ^ 2 / 2 * ‖X‖ :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have hfin : k ^ 2 * (a ^ 2 * (β₁ ^ 2 / 32)) ≤ ‖Rem N M k‖ := by linarith
  have hkk : (L / 2) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hkl 2
  have := mul_le_mul_of_nonneg_right hkk (by positivity : 0 ≤ a ^ 2 * (β₁ ^ 2 / 32))
  calc L ^ 2 * a ^ 2 * β₁ ^ 2 / 128 = (L / 2) ^ 2 * (a ^ 2 * (β₁ ^ 2 / 32)) := by ring
    _ ≤ k ^ 2 * (a ^ 2 * (β₁ ^ 2 / 32)) := this
    _ ≤ _ := hfin

/-- a lower bound for an integral over `(0,K]` from a lower bound on a subinterval -/
lemma int_lower {f : ℝ → ℝ} {K α β m : ℝ} (hint : IntegrableOn f (Ioc 0 K))
    (hnn : ∀ k, 0 ≤ f k) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ K)
    (hm : ∀ k ∈ Ioc α β, m ≤ f k) : m * (β - α) ≤ ∫ k in Ioc 0 K, f k := by
  have hsub : Ioc α β ⊆ Ioc 0 K := fun k hk => ⟨lt_of_le_of_lt hα hk.1, hk.2.trans hβ⟩
  have e : ∫ _ in Ioc α β, m = m * (β - α) := by
    rw [← intervalIntegral.integral_of_le hαβ]; simp; ring
  rw [← e]
  calc ∫ _ in Ioc α β, m ≤ ∫ k in Ioc α β, f k :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hint.mono_set hsub) measurableSet_Ioc hm
    _ ≤ ∫ k in Ioc 0 K, f k :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun k => hnn k)
          (Filter.Eventually.of_forall fun k hk => hsub hk)

/-- the final contradiction: `y ≥ s₂ L^{-p}`, `x ≤ C₀ L^{-e}`, `y ≤ C x^λ`, `λ e > p` -/
lemma remlower_contra {p e lam s2 C0 Cc L0 : ℝ} (hs2 : 0 < s2) (hC0 : 0 ≤ C0) (hlam0 : 0 ≤ lam)
    (hlam : p < lam * e)
    (H : ∀ L : ℝ, L0 ≤ L → 1 ≤ L → ∃ y x : ℝ, s2 * L ^ (-p) ≤ y ∧ 0 ≤ x ∧ x ≤ C0 * L ^ (-e) ∧
      y ≤ Cc * x ^ lam) : False := by
  have ev := (tendsto_rpow_atTop (sub_pos.2 hlam)).eventually_gt_atTop (|Cc| * C0 ^ lam / s2)
  obtain ⟨L, h1, h2, h3⟩ := (ev.and ((eventually_ge_atTop L0).and (eventually_ge_atTop 1))).exists
  have hL0 : 0 < L := by linarith
  obtain ⟨y, x, hy, hx0, hx, hyx⟩ := H L h2 h3
  have a1 : x ^ lam ≤ (C0 * L ^ (-e)) ^ lam := Real.rpow_le_rpow hx0 hx hlam0
  have a2 : (C0 * L ^ (-e)) ^ lam = C0 ^ lam * L ^ (-(lam * e)) := by
    rw [Real.mul_rpow hC0 (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
    congr 2; ring
  have a3 : Cc * x ^ lam ≤ |Cc| * (C0 ^ lam * L ^ (-(lam * e))) := by
    rw [← a2]
    calc Cc * x ^ lam ≤ |Cc| * x ^ lam :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
  have a4 : s2 * L ^ (-p) ≤ |Cc| * (C0 ^ lam * L ^ (-(lam * e))) := hy.trans (hyx.trans a3)
  have hpos : 0 < L ^ (lam * e) := Real.rpow_pos_of_pos hL0 _
  have a5 := mul_le_mul_of_nonneg_right a4 hpos.le
  have e1 : s2 * L ^ (-p) * L ^ (lam * e) = s2 * L ^ (lam * e - p) := by
    rw [mul_assoc, ← Real.rpow_add hL0]; congr 2; ring
  have e2 : |Cc| * (C0 ^ lam * L ^ (-(lam * e))) * L ^ (lam * e) = |Cc| * C0 ^ lam := by
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hL0, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [e1, e2] at a5
  rw [div_lt_iff₀ hs2] at h1
  linarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.rem_lower_pt
#print axioms PaperVerify.IM2.remlower_contra
