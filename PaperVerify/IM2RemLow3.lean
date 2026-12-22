import PaperVerify.IM2RemLow2

/-! # thm:remlower — lower bound for the resonant quadratic term -/

open MeasureTheory Set Filter Topology
open Complex (I)

namespace PaperVerify.IM2

open PaperVerify.RLM

local notation "cexp" => Complex.exp

theorem X_lower {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → b t = 0)
    {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, |b x| ≤ B) (hB1 : ∀ x ∈ Icc (0:ℝ) 1, |deriv b x| ≤ B)
    {a L k β₁ : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L) (hk : L / 2 ≤ k) (hβ : β₁ = ∫ x in (0:ℝ)..1, b x)
    (hd : 48 * B ^ 2 * |k - L| ≤ β₁ ^ 2) (hLbig : 400 * B ^ 2 ≤ β₁ ^ 2 * L) :
    a ^ 2 * (β₁ ^ 2 / 8) ≤ ‖Wf (hfun b a L) k 0 * Wf (hfun b a L) k 0 -
      2 * ∫ t in (0:ℝ)..1, Wf (hfun b a L) k t * ((hfun b a L t : ℝ) : ℂ)‖ := by
  have hbc := hb.continuous
  have hL0 : 0 < L := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = Tf b (2 * (k - L)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = Tf b 0 := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ → ℂ, E1 = fun t => Tf b (2 * k) t + 1 / 2 * Tf b (2 * k + 2 * L) t :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = fun t => (b t : ℂ) + (b t : ℂ) * (Real.cos (2 * L * t) : ℂ) :=
    ⟨_, rfl⟩
  have bcc : Continuous fun t : ℝ => (b t : ℂ) := Complex.continuous_ofReal.comp hbc
  have cosc : Continuous fun t : ℝ => ((Real.cos (2 * L * t) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have Gc : Continuous G := by rw [hG]; exact cont_Tf hbc _
  have gc : Continuous g := by rw [hg]; exact cont_Tf hbc _
  have E1c : Continuous E1 := by
    rw [hE1]; exact (cont_Tf hbc _).add (continuous_const.mul (cont_Tf hbc _))
  have cc : Continuous c := by rw [hc]; exact bcc.add (bcc.mul cosc)
  -- bounds
  have bG : ∀ t ∈ Icc (0:ℝ) 1, ‖G t‖ ≤ B := fun t ht => by rw [hG]; exact Tf_le hB _ ht
  have bg : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ B := fun t ht => by rw [hg]; exact Tf_le hB _ ht
  have bGg : ∀ t ∈ Icc (0:ℝ) 1, ‖G t - g t‖ ≤ 2 * |k - L| * B := fun t ht => by
    rw [hG, hg]; exact Tf_sub_le hbc hB (k - L) ht
  have bE1 : ∀ t ∈ Icc (0:ℝ) 1, ‖E1 t‖ ≤ 3 * B / L := fun t ht => by
    rw [hE1]
    have hν1 : (2 * k) ≠ 0 := by linarith
    have hν2 : (2 * k + 2 * L) ≠ 0 := by linarith
    have f1 := Tf_fast hb h0 hB hB1 hν1 ht
    have f2 := Tf_fast hb h0 hB hB1 hν2 ht
    have a1 : 2 * B / |2 * k| ≤ 2 * B / L := by
      rw [abs_of_pos (by linarith)]
      exact div_le_div_of_nonneg_left (by positivity) hL0 (by linarith)
    have a2 : 2 * B / |2 * k + 2 * L| ≤ 2 * B / L := by
      rw [abs_of_pos (by linarith)]
      exact div_le_div_of_nonneg_left (by positivity) hL0 (by linarith)
    calc ‖Tf b (2 * k) t + 1 / 2 * Tf b (2 * k + 2 * L) t‖
        ≤ ‖Tf b (2 * k) t‖ + ‖(1 / 2 : ℂ) * Tf b (2 * k + 2 * L) t‖ := norm_add_le _ _
      _ = ‖Tf b (2 * k) t‖ + 1 / 2 * ‖Tf b (2 * k + 2 * L) t‖ := by rw [norm_mul]; simp
      _ ≤ 2 * B / L + 1 / 2 * (2 * B / L) := by linarith [f1.trans a1, f2.trans a2]
      _ = 3 * B / L := by ring
  have bc : ∀ t ∈ Icc (0:ℝ) 1, ‖c t‖ ≤ 2 * B := fun t ht => by
    rw [hc]
    have h1 := hB t ht
    have h2 := Real.abs_cos_le_one (2 * L * t)
    calc ‖(b t : ℂ) + (b t : ℂ) * (Real.cos (2 * L * t) : ℂ)‖
        ≤ ‖(b t : ℂ)‖ + ‖(b t : ℂ) * (Real.cos (2 * L * t) : ℂ)‖ := norm_add_le _ _
      _ = |b t| + |b t| * |Real.cos (2 * L * t)| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ B + B * 1 := add_le_add h1 (mul_le_mul h1 h2 (abs_nonneg _) hB0)
      _ = 2 * B := by ring
  -- the three integrals
  obtain ⟨J, hJ⟩ : ∃ J : ℂ, J = ∫ t in (0:ℝ)..1, G t * (b t : ℂ) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℂ, C1 = ∫ t in (0:ℝ)..1, G t * (b t : ℂ) * (Real.cos (2 * L * t) : ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℂ, C2 = ∫ t in (0:ℝ)..1, E1 t * c t := ⟨_, rfl⟩
  have bC2 : ‖C2‖ ≤ 6 * B ^ 2 / L := by
    rw [hC2]
    refine (nint_le (C := 3 * B / L * (2 * B)) fun t ht => ?_).trans (le_of_eq (by ring))
    rw [norm_mul]
    exact mul_le_mul (bE1 t ht) (bc t ht) (norm_nonneg _) (by positivity)
  -- C1 by integration by parts
  have dG : ∀ t, HasDerivAt G (-((b t : ℂ) * cexp (I * ((2 * (k - L) : ℝ) : ℂ) * t))) t :=
    fun t => by rw [hG]; exact hasDerivAt_Tf hbc _ t
  have db : ∀ x, HasDerivAt (fun x => (b x : ℂ)) ((deriv b x : ℝ) : ℂ) x := fun x =>
    (((hb.differentiable (by norm_num)) x).hasDerivAt).ofReal_comp
  have dbc : Continuous fun x => ((deriv b x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cont_deriv hb h0)
  have dU : ∀ t, HasDerivAt (fun t => G t * (b t : ℂ))
      (-((b t : ℂ) * cexp (I * ((2 * (k - L) : ℝ) : ℂ) * t)) * (b t : ℂ) +
        G t * ((deriv b t : ℝ) : ℂ)) t := fun t => (dG t).mul (db t)
  have dUc : Continuous fun t : ℝ => -((b t : ℂ) * cexp (I * ((2 * (k - L) : ℝ) : ℂ) * t)) *
      (b t : ℂ) + G t * ((deriv b t : ℝ) : ℂ) :=
    (((cont_bexp hbc _).neg).mul bcc).add (Gc.mul dbc)
  have bU' : ∀ t ∈ Icc (0:ℝ) 1, ‖-((b t : ℂ) * cexp (I * ((2 * (k - L) : ℝ) : ℂ) * t)) *
      (b t : ℂ) + G t * ((deriv b t : ℝ) : ℂ)‖ ≤ 2 * B ^ 2 := fun t ht => by
    have h1 := hB t ht
    have h2 := hB1 t ht
    have h3 := bG t ht
    calc _ ≤ ‖-((b t : ℂ) * cexp (I * ((2 * (k - L) : ℝ) : ℂ) * t)) * (b t : ℂ)‖ +
          ‖G t * ((deriv b t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |b t| * |b t| + ‖G t‖ * |deriv b t| := by
          rw [norm_mul, norm_neg, norm_mul, norm_exp_I, mul_one, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ B * B + B * B := add_le_add (mul_le_mul h1 h1 (abs_nonneg _) hB0)
          (mul_le_mul h3 h2 (abs_nonneg _) hB0)
      _ = 2 * B ^ 2 := by ring
  have hosc : ∀ ν : ℝ, ν ≠ 0 →
      ‖∫ t in (0:ℝ)..1, G t * (b t : ℂ) * cexp (I * ν * t)‖ ≤ 2 * B ^ 2 / |ν| := fun ν hν => by
    have := osc_c_le dU dUc z0 (A := 0) (A' := 2 * B ^ 2) (by simp [b_one h0])
      (by simp [b_zero hb h0]) (by positivity) bU' hν
    rwa [zero_add] at this
  have bC1 : ‖C1‖ ≤ B ^ 2 / L := by
    have e : C1 = 1 / 2 * (∫ t in (0:ℝ)..1, G t * (b t : ℂ) * cexp (I * ((2 * L : ℝ) : ℂ) * t)) +
        1 / 2 * ∫ t in (0:ℝ)..1, G t * (b t : ℂ) * cexp (I * ((-(2 * L) : ℝ) : ℂ) * t) := by
      have k1 : IntervalIntegrable (fun t : ℝ => 1 / 2 * (G t * (b t : ℂ) *
          cexp (I * ((2 * L : ℝ) : ℂ) * t))) volume 0 1 :=
        (continuous_const.mul ((Gc.mul bcc).mul (cont_exp _))).intervalIntegrable _ _
      have k2 : IntervalIntegrable (fun t : ℝ => 1 / 2 * (G t * (b t : ℂ) *
          cexp (I * ((-(2 * L) : ℝ) : ℂ) * t))) volume 0 1 :=
        (continuous_const.mul ((Gc.mul bcc).mul (cont_exp _))).intervalIntegrable _ _
      rw [hC1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add k1 k2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      show G t * (b t : ℂ) * ((Real.cos (2 * L * t) : ℝ) : ℂ) = _
      rw [show I * ((2 * L : ℝ) : ℂ) * (t : ℂ) = I * (2 * L * t) by push_cast; ring,
        show I * ((-(2 * L) : ℝ) : ℂ) * (t : ℂ) = -(I * (2 * L * t)) by push_cast; ring]
      push_cast
      rw [cos_exp]
      ring
    have o1 := hosc (2 * L) (by linarith)
    have o2 := hosc (-(2 * L)) (by linarith)
    rw [abs_of_pos (by linarith)] at o1
    rw [abs_neg, abs_of_pos (by linarith)] at o2
    rw [e]
    calc _ ≤ ‖(1 / 2 : ℂ) * ∫ t in (0:ℝ)..1, G t * (b t : ℂ) * cexp (I * ((2 * L : ℝ) : ℂ) * t)‖ +
          ‖(1 / 2 : ℂ) * ∫ t in (0:ℝ)..1, G t * (b t : ℂ) *
            cexp (I * ((-(2 * L) : ℝ) : ℂ) * t)‖ := norm_add_le _ _
      _ ≤ 1 / 2 * (2 * B ^ 2 / (2 * L)) + 1 / 2 * (2 * B ^ 2 / (2 * L)) := by
          rw [norm_mul, norm_mul]
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
          rw [this]
          linarith
      _ = B ^ 2 / L := by field_simp; ring
  -- J
  have hgJ : ∫ t in (0:ℝ)..1, g t * (b t : ℂ) = (β₁ : ℂ) ^ 2 / 2 := by
    have dg : ∀ t, HasDerivAt g (-(b t : ℂ)) t := fun t => by
      have := hasDerivAt_Tf hbc 0 t
      rw [show I * ((0:ℝ) : ℂ) * (t : ℂ) = 0 by push_cast; ring, Complex.exp_zero, mul_one] at this
      rw [hg]; exact this
    have dgg : ∀ t, HasDerivAt (fun t => g t * g t) (-(2 * (g t * (b t : ℂ)))) t := fun t =>
      ((dg t).mul (dg t)).congr_deriv (by ring)
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => dgg t) ((continuous_const.mul (gc.mul bcc)).neg.intervalIntegrable _ _)
    have g1 : g 1 = 0 := by rw [hg]; exact Tf_one 0
    have g0 : g 0 = (β₁ : ℂ) := by
      rw [hg, hβ]
      unfold Tf
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show (b s : ℂ) * cexp (I * ((0:ℝ) : ℂ) * s) = (b s : ℂ)
      rw [show I * ((0:ℝ) : ℂ) * (s : ℂ) = 0 by push_cast; ring, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, g1, g0] at ftc
    linear_combination (-1 / 2 : ℂ) * ftc
  have bβ : ‖(β₁ : ℂ)‖ ≤ B := by
    have : g 0 = (β₁ : ℂ) := by
      rw [hg, hβ]
      unfold Tf
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show (b s : ℂ) * cexp (I * ((0:ℝ) : ℂ) * s) = (b s : ℂ)
      rw [show I * ((0:ℝ) : ℂ) * (s : ℂ) = 0 by push_cast; ring, Complex.exp_zero, mul_one]
    rw [← this]; exact bg 0 z0
  have hg0 : g 0 = (β₁ : ℂ) := by
    rw [hg, hβ]
    unfold Tf
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show (b s : ℂ) * cexp (I * ((0:ℝ) : ℂ) * s) = (b s : ℂ)
    rw [show I * ((0:ℝ) : ℂ) * (s : ℂ) = 0 by push_cast; ring, Complex.exp_zero, mul_one]
  have bJ : ‖J - (β₁ : ℂ) ^ 2 / 2‖ ≤ 2 * |k - L| * B ^ 2 := by
    have m1 : IntervalIntegrable (fun t : ℝ => G t * (b t : ℂ)) volume 0 1 :=
      (Gc.mul bcc).intervalIntegrable _ _
    have m2 : IntervalIntegrable (fun t : ℝ => g t * (b t : ℂ)) volume 0 1 :=
      (gc.mul bcc).intervalIntegrable _ _
    rw [← hgJ, hJ, ← intervalIntegral.integral_sub m1 m2]
    refine (nint_le (C := 2 * |k - L| * B * B) fun t ht => ?_).trans (le_of_eq (by ring))
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (bGg t ht) (hB t ht) (abs_nonneg _) (by positivity)
  have bH : ‖G 0 ^ 2 - (β₁ : ℂ) ^ 2‖ ≤ 4 * |k - L| * B ^ 2 := by
    have e : G 0 ^ 2 - (β₁ : ℂ) ^ 2 = (G 0 - g 0) * (G 0 + (β₁ : ℂ)) := by rw [hg0]; ring
    rw [e, norm_mul]
    have h1 := bGg 0 z0
    have h2 : ‖G 0 + (β₁ : ℂ)‖ ≤ B + B := (norm_add_le _ _).trans (add_le_add (bG 0 z0) bβ)
    calc ‖G 0 - g 0‖ * ‖G 0 + (β₁ : ℂ)‖ ≤ 2 * |k - L| * B * (B + B) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * |k - L| * B ^ 2 := by ring
  -- assemble
  have hW : ∀ t, Wf (hfun b a L) k t = (a : ℂ) * (1 / 2 * G t + E1 t) := fun t => by
    rw [Wf_dec hbc, hG, hE1]; ring
  have hh : ∀ t, ((hfun b a L t : ℝ) : ℂ) = (a : ℂ) * c t := fun t => by
    rw [hc]; unfold hfun; push_cast; ring
  have hsplit : ∫ t in (0:ℝ)..1, (1 / 2 * G t + E1 t) * c t = 1 / 2 * J + 1 / 2 * C1 + C2 := by
    have i1 : IntervalIntegrable (fun t => 1 / 2 * (G t * (b t : ℂ))) volume 0 1 :=
      (continuous_const.mul (Gc.mul bcc)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => 1 / 2 * (G t * (b t : ℂ) *
        (Real.cos (2 * L * t) : ℂ))) volume 0 1 :=
      (continuous_const.mul ((Gc.mul bcc).mul cosc)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => E1 t * c t) volume 0 1 :=
      (E1c.mul cc).intervalIntegrable _ _
    have e : ∀ t, (1 / 2 * G t + E1 t) * c t = 1 / 2 * (G t * (b t : ℂ)) +
        1 / 2 * (G t * (b t : ℂ) * (Real.cos (2 * L * t) : ℂ)) + E1 t * c t := fun t => by
      have : c t = (b t : ℂ) + (b t : ℂ) * (Real.cos (2 * L * t) : ℂ) := by rw [hc]
      rw [this]; ring
    rw [intervalIntegral.integral_congr (fun t _ => e t),
      intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hJ, hC1, hC2]
  have hX : Wf (hfun b a L) k 0 * Wf (hfun b a L) k 0 -
      2 * ∫ t in (0:ℝ)..1, Wf (hfun b a L) k t * ((hfun b a L t : ℝ) : ℂ) =
      (a : ℂ) ^ 2 * ((1 / 2 * G 0 + E1 0) ^ 2 - 2 * (1 / 2 * J + 1 / 2 * C1 + C2)) := by
    have e : ∀ t, Wf (hfun b a L) k t * ((hfun b a L t : ℝ) : ℂ) =
        (a : ℂ) ^ 2 * ((1 / 2 * G t + E1 t) * c t) := fun t => by rw [hW, hh]; ring
    rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul,
      hsplit, hW]
    ring
  rw [hX, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = (1 / 2 * G 0 + E1 0) ^ 2 - 2 * (1 / 2 * J + 1 / 2 * C1 + C2) :=
    ⟨_, rfl⟩
  rw [← hY]
  have hYe : Y + (β₁ : ℂ) ^ 2 / 4 = (G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4 + G 0 * E1 0 + E1 0 ^ 2 -
      (J - (β₁ : ℂ) ^ 2 / 2) - C1 - 2 * C2 := by rw [hY]; ring
  have e0 := bE1 0 z0
  have g0' := bG 0 z0
  have hBL : 0 ≤ 3 * B / L := by positivity
  have n1 : ‖(G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4‖ ≤ |k - L| * B ^ 2 := by
    rw [norm_div]
    have : ‖(4:ℂ)‖ = 4 := by simp
    rw [this, div_le_iff₀ (by norm_num)]
    linarith
  have n2 : ‖G 0 * E1 0‖ ≤ B * (3 * B / L) := by
    rw [norm_mul]; exact mul_le_mul g0' e0 (norm_nonneg _) hB0
  have n3 : ‖E1 0 ^ 2‖ ≤ (3 * B / L) ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) e0 2
  have n4 : ‖(2:ℂ) * C2‖ ≤ 2 * (6 * B ^ 2 / L) := by
    rw [norm_mul]
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this]; linarith
  have hsum : ‖Y + (β₁ : ℂ) ^ 2 / 4‖ ≤ 3 * |k - L| * B ^ 2 + 25 * B ^ 2 / L := by
    rw [hYe]
    have t1 := norm_sub_le ((G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4 + G 0 * E1 0 + E1 0 ^ 2 -
      (J - (β₁ : ℂ) ^ 2 / 2) - C1) (2 * C2)
    have t2 := norm_sub_le ((G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4 + G 0 * E1 0 + E1 0 ^ 2 -
      (J - (β₁ : ℂ) ^ 2 / 2)) C1
    have t3 := norm_sub_le ((G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4 + G 0 * E1 0 + E1 0 ^ 2)
      (J - (β₁ : ℂ) ^ 2 / 2)
    have t4 := norm_add_le ((G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4 + G 0 * E1 0) (E1 0 ^ 2)
    have t5 := norm_add_le ((G 0 ^ 2 - (β₁ : ℂ) ^ 2) / 4) (G 0 * E1 0)
    have q1 : (3 * B / L) ^ 2 ≤ 9 * B ^ 2 / L := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hL0]
      nlinarith [mul_nonneg (sq_nonneg B) (mul_nonneg hL0.le (by linarith : 0 ≤ L - 1))]
    have q2 : B * (3 * B / L) = 3 * B ^ 2 / L := by ring
    have q3 : 2 * (6 * B ^ 2 / L) = 12 * B ^ 2 / L := by ring
    have q4 : 3 * B ^ 2 / L + 9 * B ^ 2 / L + B ^ 2 / L + 12 * B ^ 2 / L = 25 * B ^ 2 / L := by
      ring
    linarith
  have s1 : 3 * |k - L| * B ^ 2 ≤ β₁ ^ 2 / 16 := by linarith
  have s2 : 25 * B ^ 2 / L ≤ β₁ ^ 2 / 16 := by
    rw [div_le_iff₀ hL0]; linarith
  have hβn : ‖(β₁ : ℂ) ^ 2 / 4‖ = β₁ ^ 2 / 4 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : ‖(4:ℂ)‖ = 4 := by simp
    rw [this]
  have tri : ‖(β₁ : ℂ) ^ 2 / 4‖ ≤ ‖Y + (β₁ : ℂ) ^ 2 / 4‖ + ‖Y‖ := by
    have := norm_sub_le (Y + (β₁ : ℂ) ^ 2 / 4) Y
    rwa [add_sub_cancel_left] at this
  rw [hβn] at tri
  linarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.X_lower
