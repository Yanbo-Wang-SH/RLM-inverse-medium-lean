import PaperVerify.IM2SemM

/-! # A first-order fractional estimate with an `L²` top level

For `u` continuous on `[0,1]` with weak derivative `g ∈ L²` and `[g]_σ < ∞`:
`‖g‖² ≤ 400 N² ‖u‖² + 401 N^{-2σ} [g]²_σ` for every `N ≥ 1`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem Sem_mono Sem_sum_le)

lemma ofReal_intL {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf) (ae_of_all _ h0)

lemma sq_sub_int {g : ℝ → ℝ} {a b : ℝ} (hgi : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) (m : ℝ) :
    IntervalIntegrable (fun y => (g y - m) ^ 2) volume a b := by
  have e : (fun y => (g y - m) ^ 2) = fun y => g y ^ 2 - 2 * m * g y + m ^ 2 := by
    funext y; ring
  rw [e]; exact (hg2.sub (hgi.const_mul (2 * m))).add intervalIntegrable_const

lemma sq_sub_int' {g : ℝ → ℝ} {a b : ℝ} (hgi : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) (c : ℝ) :
    IntervalIntegrable (fun y => (c - g y) ^ 2) volume a b := by
  have e : (fun y => (c - g y) ^ 2) = fun y => g y ^ 2 - 2 * c * g y + c ^ 2 := by
    funext y; ring
  rw [e]; exact (hg2.sub (hgi.const_mul (2 * c))).add intervalIntegrable_const

/-- `∫_a^b (g x - g y)² dy = (b-a)(g x - m)² + ∫_a^b (g y - m)² dy`, `m` the mean -/
lemma var_identityL {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hgi : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) (x : ℝ) :
    ∫ y in a..b, (g x - g y) ^ 2 = (b - a) * (g x - (∫ y in a..b, g y) / (b - a)) ^ 2 +
      ∫ y in a..b, (g y - (∫ y in a..b, g y) / (b - a)) ^ 2 := by
  set m := (∫ y in a..b, g y) / (b - a)
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hI : ∫ y in a..b, (g y - m) = 0 := by
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
    simp only [m]; field_simp; ring
  have i1 : IntervalIntegrable (fun y => g y - m) volume a b := hgi.sub intervalIntegrable_const
  have i2 : IntervalIntegrable (fun y => (g y - m) ^ 2) volume a b :=
    sq_sub_int hgi hg2 m
  calc ∫ y in a..b, (g x - g y) ^ 2
      = ∫ y in a..b, ((g x - m) ^ 2 + (-2 * (g x - m)) * (g y - m) + (g y - m) ^ 2) :=
        intervalIntegral.integral_congr fun y _ => by ring
    _ = _ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add (i1.const_mul _)) i2,
          intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
          intervalIntegral.integral_const_mul, hI, intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- **oscillation bound** `∫_a^b (g - m)² ≤ (b-a)^{2σ} [g]²_{σ,(a,b)}` -/
lemma osc_leL {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgi : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    ENNReal.ofReal (∫ x in a..b, (g x - (∫ y in a..b, g y) / (b - a)) ^ 2) ≤
      ENNReal.ofReal ((b - a) ^ (2 * σ)) * Sem σ g a b := by
  set m := (∫ y in a..b, g y) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  rw [ofReal_intL (f := fun x => (g x - m) ^ 2) hab.le (sq_sub_int hgi hg2 m)
    fun x => sq_nonneg _]
  unfold Sem
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
  have hxI : x ∈ Icc a b := Ioc_subset_Icc_self hx
  have hpt : (g x - m) ^ 2 ≤ (b - a)⁻¹ * ∫ y in a..b, (g x - g y) ^ 2 := by
    rw [var_identityL hab hgi hg2 x]
    have : 0 ≤ ∫ y in a..b, (g y - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun y _ => sq_nonneg _
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
    have : 0 ≤ (b - a)⁻¹ * ∫ y in a..b, (g y - m) ^ 2 := mul_nonneg (inv_nonneg.2 hba.le) this
    linarith
  have hcy : IntervalIntegrable (fun y => (g x - g y) ^ 2) volume a b :=
    sq_sub_int' hgi hg2 (g x)
  calc ENNReal.ofReal ((g x - m) ^ 2)
      ≤ ENNReal.ofReal ((b - a)⁻¹ * ∫ y in a..b, (g x - g y) ^ 2) := ENNReal.ofReal_le_ofReal hpt
    _ = ENNReal.ofReal (b - a)⁻¹ * ∫⁻ y in Ioc a b, ENNReal.ofReal ((g x - g y) ^ 2) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hba.le), ofReal_intL (f := fun y => (g x - g y) ^ 2) hab.le hcy fun y => sq_nonneg _]
    _ ≤ ENNReal.ofReal (b - a)⁻¹ * ∫⁻ y in Ioc a b, ENNReal.ofReal ((b - a) ^ (1 + 2 * σ)) *
          ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
        have hyI : y ∈ Icc a b := Ioc_subset_Icc_self hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rcases eq_or_ne x y with rfl | hne
        · simp
        · have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
          have hdb : |x - y| ≤ b - a := by
            rw [abs_le]; constructor <;> linarith [hxI.1, hxI.2, hyI.1, hyI.2]
          have hp : |x - y| ^ (1 + 2 * σ) ≤ (b - a) ^ (1 + 2 * σ) :=
            Real.rpow_le_rpow hd.le hdb (by linarith)
          have hp0 : 0 < |x - y| ^ (1 + 2 * σ) := Real.rpow_pos_of_pos hd _
          rw [mul_div_assoc']
          rw [le_div_iff₀ hp0]
          have := mul_le_mul_of_nonneg_left hp (sq_nonneg (g x - g y))
          linarith [mul_comm ((b - a) ^ (1 + 2 * σ)) ((g x - g y) ^ 2)]
    _ = ENNReal.ofReal ((b - a) ^ (2 * σ)) * ∫⁻ y in Ioc a b,
          ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hba.le)]
        congr 2
        rw [Real.rpow_add hba, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

/-- the real form of `osc_le` -/
lemma osc_le'L {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgi : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) (hS : Sem σ g a b ≠ ⊤) :
    ∫ x in a..b, (g x - (∫ y in a..b, g y) / (b - a)) ^ 2 ≤
      (b - a) ^ (2 * σ) * (Sem σ g a b).toReal := by
  have h := osc_leL hσ hab hgi hg2
  have h0 : 0 ≤ ∫ x in a..b, (g x - (∫ y in a..b, g y) / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) h
  rwa [ENNReal.toReal_ofReal h0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_pos.2 hab).le _)] at this

/-- local first-order estimate on `[a,b]` -/
lemma local1 {σ : ℝ} (hσ : 0 ≤ σ) {u g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn u (Icc a b)) (hw : WDer u g a b)
    (hgi : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) (hS : Sem σ g a b ≠ ⊤) :
    (b - a) ^ 2 * ∫ x in a..b, g x ^ 2 ≤
      400 * (∫ x in a..b, u x ^ 2) +
        401 * (b - a) ^ 2 * ((b - a) ^ (2 * σ) * (Sem σ g a b).toReal) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = b - a := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact sub_pos.2 hab
  have hb : b = a + ε := by rw [hε]; ring
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∫ y in a..b, g y) / (b - a) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : ℝ, O = ∫ x in a..b, (g x - m) ^ 2 := ⟨_, rfl⟩
  have hO0 : 0 ≤ O := by
    rw [hO]; exact intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hOS : O ≤ (b - a) ^ (2 * σ) * (Sem σ g a b).toReal := by
    rw [hO, hm]; exact osc_le'L hσ hab hgi hg2 hS
  have i1 : IntervalIntegrable (fun y => g y - m) volume a b := hgi.sub intervalIntegrable_const
  have i2 : IntervalIntegrable (fun y => (g y - m) ^ 2) volume a b := sq_sub_int hgi hg2 m
  have hI : ∫ y in a..b, (g y - m) = 0 := by
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have : (b - a) * m = ∫ y in a..b, g y := by rw [hm]; field_simp
    linarith
  have hsplit : ∫ x in a..b, g x ^ 2 = ε * m ^ 2 + O := by
    calc ∫ x in a..b, g x ^ 2
        = ∫ x in a..b, (m ^ 2 + (2 * m) * (g x - m) + (g x - m) ^ 2) :=
          intervalIntegral.integral_congr fun x _ => by ring
      _ = _ := by
          rw [intervalIntegral.integral_add (intervalIntegrable_const.add (i1.const_mul _)) i2,
            intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
            intervalIntegral.integral_const_mul, hI, intervalIntegral.integral_const, smul_eq_mul,
            ← hO, ← hε]
          ring
  have hw' : ∀ x ∈ Icc a b, u x - (u a + m * (x - a)) = ∫ t in a..x, (g t - m) := fun x hx => by
    have sub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hx.2
    rw [intervalIntegral.integral_sub (hgi.mono_set sub) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← hw a (left_mem_Icc.2 hab.le) x hx hx.1]
    ring
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ t in a..b, |g t - m| := ⟨_, rfl⟩
  have hVsq : V ^ 2 ≤ ε * O := by
    have hsq' : IntervalIntegrable (fun t => (g t - m) * (g t - m)) volume a b := by
      simpa only [sq] using i2
    have h := PaperVerify.Interp.cs_interval (f := fun t => |g t - m|) (g := fun _ => (1:ℝ))
      hab.le (by simpa only [abs_mul_abs_self] using hsq') intervalIntegrable_const
      (by simpa only [mul_one] using i1.abs)
    simp only [mul_one, abs_mul_abs_self, intervalIntegral.integral_const, smul_eq_mul] at h
    have e : ∫ t in a..b, (g t - m) * (g t - m) = O := by
      rw [hO]; exact intervalIntegral.integral_congr fun t _ => by ring
    rw [e, ← hV, ← hε] at h
    linarith
  have hwb : ∀ x ∈ Icc a b, (u x - (u a + m * (x - a))) ^ 2 ≤ ε * O := fun x hx => by
    have h1 : |u x - (u a + m * (x - a))| ≤ V := by
      rw [hw' x hx, hV]
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun y => abs_nonneg _) i1.abs
    have h2 : (u x - (u a + m * (x - a))) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hlin : ∫ x in a..b, (u a + m * (x - a)) ^ 2 ≤
      2 * (∫ x in a..b, u x ^ 2) + 2 * ε ^ 2 * O := by
    have iu : IntervalIntegrable (fun x => 2 * u x ^ 2) volume a b :=
      (continuousOn_const.mul (psq hc)).intervalIntegrable_of_Icc hab.le
    have il : IntervalIntegrable (fun x => (u a + m * (x - a)) ^ 2) volume a b := by
      apply Continuous.intervalIntegrable; fun_prop
    have h := intervalIntegral.integral_mono_on hab.le il
      (g := fun x => 2 * u x ^ 2 + 2 * (ε * O)) (iu.add intervalIntegrable_const)
      (fun x hx => by
        have := hwb x hx
        show (u a + m * (x - a)) ^ 2 ≤ 2 * u x ^ 2 + 2 * (ε * O)
        nlinarith [sq_nonneg (2 * u x - (u a + m * (x - a)))])
    rw [intervalIntegral.integral_add iu intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      ← hε] at h
    have e : ε * (2 * (ε * O)) = 2 * ε ^ 2 * O := by ring
    rw [e] at h
    exact h
  have hmk := PaperVerify.InterpFrac.markov a ε (u a) m 0 0 hε0.le
  have e1 : ∫ x in a..a + ε, (m + 2 * 0 * (x - a) + 3 * 0 * (x - a) ^ 2) ^ 2 = ε * m ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => m ^ 2) (fun x _ => by
      show (m + 2 * 0 * (x - a) + 3 * 0 * (x - a) ^ 2) ^ 2 = m ^ 2
      ring), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have e2 : ∫ x in a..a + ε, (u a + m * (x - a) + 0 * (x - a) ^ 2 + 0 * (x - a) ^ 3) ^ 2 =
      ∫ x in a..a + ε, (u a + m * (x - a)) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by
      show (u a + m * (x - a) + 0 * (x - a) ^ 2 + 0 * (x - a) ^ 3) ^ 2 = (u a + m * (x - a)) ^ 2
      ring
  rw [e1, e2, ← hb] at hmk
  rw [← hε] at hOS ⊢
  rw [hsplit]
  have h9 := mul_le_mul_of_nonneg_left hOS (sq_nonneg ε)
  nlinarith

/-- the first-order fractional estimate on `N` subintervals -/
theorem order1_frac {σ : ℝ} (hσ : 0 ≤ σ) {u g : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hw : WDer u g 0 1) (hgi : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1) (hS : Sem σ g 0 1 ≠ ⊤) (N : ℕ)
    (hN : 0 < N) :
    ∫ x in (0:ℝ)..1, g x ^ 2 ≤ 400 * (N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, u x ^ 2) +
      401 * ((N:ℝ) ^ (-(2 * σ)) * (Sem σ g 0 1).toReal) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  have e : (1 / (N:ℝ)) ^ (2 * σ) = (N:ℝ) ^ (-(2 * σ)) := by
    rw [one_div, Real.inv_rpow hN'.le, Real.rpow_neg hN'.le]
  have hSk : ∀ k ∈ Finset.range N, Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N) ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top hS (Sem_mono σ g (by positivity) (by
      rw [div_le_one hN']
      have : k + 1 ≤ N := Finset.mem_range.1 hk
      exact_mod_cast this))
  have hsumS : ∑ k ∈ Finset.range N, (Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal ≤
      (Sem σ g 0 1).toReal := by
    rw [← ENNReal.toReal_sum hSk]
    exact ENNReal.toReal_mono hS (Sem_sum_le σ g N hN)
  have hk : ∀ k ∈ Finset.range N, ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, g x ^ 2 ≤
      400 * (N:ℝ) ^ 2 * (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) +
        401 * ((N:ℝ) ^ (-(2 * σ)) * (Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal) :=
    fun k hk => by
      obtain ⟨hlt, hs⟩ := part_sub hN (Finset.mem_range.1 hk)
      have hsu : uIcc ((k:ℝ) / N) (((k:ℝ) + 1) / N) ⊆ uIcc (0:ℝ) 1 := by
        rw [uIcc_of_le hlt.le, uIcc_of_le zero_le_one]; exact hs
      have h := local1 hσ hlt (hc.mono hs) (fun x hx y hy hxy => hw x (hs hx) y (hs hy) hxy)
        (hgi.mono_set hsu) (hg2.mono_set hsu) (hSk k hk)
      have hlen : ((k:ℝ) + 1) / N - (k:ℝ) / N = 1 / N := by field_simp; ring
      rw [hlen, e] at h
      generalize (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, g x ^ 2) = I1 at h ⊢
      generalize (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) = I0 at h ⊢
      generalize (Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal = S at h ⊢
      generalize (N:ℝ) ^ (-(2 * σ)) = P at h ⊢
      have := mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))
      have e1 : (N:ℝ) ^ 2 * ((1 / (N:ℝ)) ^ 2 * I1) = I1 := by field_simp
      have e2 : (N:ℝ) ^ 2 * (400 * I0 + 401 * (1 / (N:ℝ)) ^ 2 * (P * S)) =
          400 * (N:ℝ) ^ 2 * I0 + 401 * (P * S) := by field_simp
      rw [e1, e2] at this
      exact this
  have s1 := sum_partsL hg2 hN
  have s0 := sum_parts (f := fun x => u x ^ 2) (psq hc) hN
  have hP0 : 0 ≤ (N:ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg hN'.le _
  calc ∫ x in (0:ℝ)..1, g x ^ 2
      = ∑ k ∈ Finset.range N, ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, g x ^ 2 := s1.symm
    _ ≤ ∑ k ∈ Finset.range N,
          (400 * (N:ℝ) ^ 2 * (∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, u x ^ 2) +
            401 * ((N:ℝ) ^ (-(2 * σ)) *
              (Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal)) := Finset.sum_le_sum hk
    _ = 400 * (N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, u x ^ 2) + 401 * ((N:ℝ) ^ (-(2 * σ)) *
          ∑ k ∈ Finset.range N, (Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s0]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hsumS hP0
        linarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.order1_frac
