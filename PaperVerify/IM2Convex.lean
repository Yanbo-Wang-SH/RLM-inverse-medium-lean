import PaperVerify.IM2Step

/-! # convexity of the class `Z` (`H^s`, `s = 3 + σ`)

For `M, M'` in the class and `t ∈ [0,1]`, the medium `cvx M M' t` with
`q_t = (1-t) q + t q̃` is in the class (the squared `H^s` distance to `q_ref` is convex:
pointwise convexity of the square, for the `L²` parts and for the Slobodeckij seminorm), and
`‖q_t - q‖²_{H^s} = t² ‖q̃ - q‖²_{H^s}`. -/

open MeasureTheory Set
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem kernel_meas)

section sem

variable {σ : ℝ} {g h : ℝ → ℝ}

lemma sem_mi (hf : Continuous g) (σ a b : ℝ) : Measurable fun x => ∫⁻ y in Ioc a b,
    ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) :=
  (kernel_meas hf σ).lintegral_prod_right' (ν := volume.restrict (Ioc a b))

lemma sem_my (hf : Continuous g) (σ x : ℝ) : Measurable fun y =>
    ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) :=
  (((measurable_const.sub hf.measurable).pow_const 2).div
    ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.pow_const _)).ennreal_ofReal

/-- convexity of `[·]²_σ` -/
lemma Sem_convex (σ : ℝ) (hg : Continuous g) (hh : Continuous h) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (a b : ℝ) :
    Sem σ (fun x => (1 - t) * g x + t * h x) a b ≤
      ENNReal.ofReal (1 - t) * Sem σ g a b + ENNReal.ofReal t * Sem σ h a b := by
  have h1t : 0 ≤ 1 - t := by linarith
  have pt : ∀ x y, ENNReal.ofReal (((1 - t) * g x + t * h x - ((1 - t) * g y + t * h y)) ^ 2 /
      |x - y| ^ (1 + 2 * σ)) ≤
      ENNReal.ofReal (1 - t) * ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) +
        ENNReal.ofReal t * ENNReal.ofReal ((h x - h y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
    intro x y
    have hd : 0 ≤ |x - y| ^ (1 + 2 * σ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [← ENNReal.ofReal_mul h1t, ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_add (mul_nonneg h1t (div_nonneg (sq_nonneg _) hd))
        (mul_nonneg ht0 (div_nonneg (sq_nonneg _) hd))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hd
    nlinarith [mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg ((g x - g y) - (h x - h y)))]
  unfold Sem
  calc ∫⁻ x in Ioc a b, ∫⁻ y in Ioc a b,
        ENNReal.ofReal (((1 - t) * g x + t * h x - ((1 - t) * g y + t * h y)) ^ 2 /
          |x - y| ^ (1 + 2 * σ))
      ≤ ∫⁻ x in Ioc a b, ((ENNReal.ofReal (1 - t) * ∫⁻ y in Ioc a b,
            ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))) +
          ENNReal.ofReal t * ∫⁻ y in Ioc a b,
            ENNReal.ofReal ((h x - h y) ^ 2 / |x - y| ^ (1 + 2 * σ))) := by
        refine lintegral_mono fun x => ?_
        refine (lintegral_mono fun y => pt x y).trans (le_of_eq ?_)
        rw [lintegral_add_left ((sem_my hg σ x).const_mul _), lintegral_const_mul _ (sem_my hg σ x),
          lintegral_const_mul _ (sem_my hh σ x)]
    _ = _ := by
        rw [lintegral_add_left ((sem_mi hg σ a b).const_mul _),
          lintegral_const_mul _ (sem_mi hg σ a b), lintegral_const_mul _ (sem_mi hh σ a b)]

lemma Sem_convex_toReal (hg : Continuous g) (hh : Continuous h) (fg : Sem σ g 0 1 ≠ ⊤)
    (fh : Sem σ h 0 1 ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Sem σ (fun x => (1 - t) * g x + t * h x) 0 1 ≠ ⊤ ∧
      (Sem σ (fun x => (1 - t) * g x + t * h x) 0 1).toReal ≤
        (1 - t) * (Sem σ g 0 1).toReal + t * (Sem σ h 0 1).toReal := by
  have h1 := Sem_convex σ hg hh ht0 ht1 0 1
  have f1 : ENNReal.ofReal (1 - t) * Sem σ g 0 1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fg
  have f2 : ENNReal.ofReal t * Sem σ h 0 1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fh
  have hfin : ENNReal.ofReal (1 - t) * Sem σ g 0 1 + ENNReal.ofReal t * Sem σ h 0 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨f1, f2⟩
  refine ⟨ne_top_of_le_ne_top hfin h1, ?_⟩
  have := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_add f1 f2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0] at this

/-- homogeneity of `[·]²_σ` -/
lemma Sem_smul (σ : ℝ) (hg : Continuous g) (t a b : ℝ) :
    Sem σ (fun x => t * g x) a b = ENNReal.ofReal (t ^ 2) * Sem σ g a b := by
  have pt : ∀ x y, ENNReal.ofReal ((t * g x - t * g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
    intro x y
    rw [← ENNReal.ofReal_mul (sq_nonneg t)]
    congr 1
    ring
  have inner : ∀ x, ∫⁻ y in Ioc a b, ENNReal.ofReal (t ^ 2) *
      ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) =
      ENNReal.ofReal (t ^ 2) * ∫⁻ y in Ioc a b,
        ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) :=
    fun x => lintegral_const_mul _ (sem_my hg σ x)
  unfold Sem
  simp only [pt, inner]
  exact lintegral_const_mul _ (sem_mi hg σ a b)

end sem

/-- convexity of `∫ (·)²` -/
lemma int_cvx_le {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x in (0:ℝ)..1, ((1 - t) * u x + t * v x) ^ 2 ≤
      (1 - t) * (∫ x in (0:ℝ)..1, u x ^ 2) + t * ∫ x in (0:ℝ)..1, v x ^ 2 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have i1 : IntervalIntegrable (fun x => (1 - t) * u x ^ 2) volume 0 1 :=
    ((hu.pow 2).intervalIntegrable_of_Icc zero_le_one).const_mul _
  have i2 : IntervalIntegrable (fun x => t * v x ^ 2) volume 0 1 :=
    ((hv.pow 2).intervalIntegrable_of_Icc zero_le_one).const_mul _
  have i12 : IntervalIntegrable (fun x => (1 - t) * u x ^ 2 + t * v x ^ 2) volume 0 1 := i1.add i2
  have iL : IntervalIntegrable (fun x => ((1 - t) * u x + t * v x) ^ 2) volume 0 1 :=
    (((continuousOn_const.mul hu).add (continuousOn_const.mul hv)).pow 2).intervalIntegrable_of_Icc
      zero_le_one
  have h := intervalIntegral.integral_mono_on zero_le_one iL i12 fun x _ => by
    show ((1 - t) * u x + t * v x) ^ 2 ≤ (1 - t) * u x ^ 2 + t * v x ^ 2
    nlinarith [mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (u x - v x))]
  rwa [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h

section medium

variable {σ : ℝ}

/-- the convex combination `(1-t) q + t q̃` as a medium -/
noncomputable def cvx (M M' : MedHs σ) {μ t : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + M.q x)
    (lb' : ∀ x, μ ≤ 1 + M'.q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : MedHs σ where
  q := fun x => (1 - t) * M.q x + t * M'.q x
  q1 := fun x => (1 - t) * M.q1 x + t * M'.q1 x
  q2 := fun x => (1 - t) * M.q2 x + t * M'.q2 x
  q3 := fun x => (1 - t) * M.q3 x + t * M'.q3 x
  μ0 := μ
  hμ0 := hμ
  hd := fun x => ((M.hd x).const_mul (1 - t)).add ((M'.hd x).const_mul t)
  hc1 := (continuous_const.mul M.hc1).add (continuous_const.mul M'.hc1)
  h0 := fun x hx => by simp [M.h0 x hx, M'.h0 x hx]
  hμ := fun x => by
    have a := mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith [lb x] : 0 ≤ 1 + M.q x - μ)
    have b := mul_nonneg ht0 (by linarith [lb' x] : 0 ≤ 1 + M'.q x - μ)
    nlinarith
  hd2 := fun x hx => ((M.hd2 x hx).const_mul (1 - t)).add ((M'.hd2 x hx).const_mul t)
  hd3 := fun x hx => ((M.hd3 x hx).const_mul (1 - t)).add ((M'.hd3 x hx).const_mul t)
  hc2 := (continuousOn_const.mul M.hc2).add (continuousOn_const.mul M'.hc2)
  hc3 := (continuousOn_const.mul M.hc3).add (continuousOn_const.mul M'.hc3)
  hm2 := (M.hm2.const_mul _).add (M'.hm2.const_mul _)
  c3 := (continuous_const.mul M.c3).add (continuous_const.mul M'.c3)
  fin := (Sem_convex_toReal M.c3 M'.c3 M.fin M'.fin ht0 ht1).1

lemma sem_sub_fin (M : MedHs σ) (r : RefS σ) : Sem σ (fun x => M.q3 x - r.r3 x) 0 1 ≠ ⊤ :=
  (Sem_toReal_le (h := fun x => -r.r3 x) M.c3 r.c3.neg M.fin (by rw [Sem_neg]; exact r.fin)
    (F := fun x => M.q3 x - r.r3 x) (fun x => by ring)).1

/-- **convexity of `Z`** -/
theorem cvx_InZ {M M' : MedHs σ} {μ R t : ℝ} {r : RefS σ} (hZ : M.InZHs μ r R)
    (hZ' : M'.InZHs μ r R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cvx M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).InZHs μ r R := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨hZ.hμ, fun x => (cvx M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).hμ x, ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := M.cont
  obtain ⟨b0, b1, b2, b3⟩ := M'.cont
  have c3 : ContinuousOn r.r3 (Icc 0 1) := r.c3.continuousOn
  have e0 := int_cvx_le (u := fun x => M.q x - r.r0 x) (v := fun x => M'.q x - r.r0 x)
    (a0.sub r.c0) (b0.sub r.c0) ht0 ht1
  have e1 := int_cvx_le (u := fun x => M.q1 x - r.r1 x) (v := fun x => M'.q1 x - r.r1 x)
    (a1.sub r.c1) (b1.sub r.c1) ht0 ht1
  have e2 := int_cvx_le (u := fun x => M.q2 x - r.r2 x) (v := fun x => M'.q2 x - r.r2 x)
    (a2.sub r.c2) (b2.sub r.c2) ht0 ht1
  have e3 := int_cvx_le (u := fun x => M.q3 x - r.r3 x) (v := fun x => M'.q3 x - r.r3 x)
    (a3.sub c3) (b3.sub c3) ht0 ht1
  have e4 := (Sem_convex_toReal (g := fun x => M.q3 x - r.r3 x) (h := fun x => M'.q3 x - r.r3 x)
    (M.c3.sub r.c3) (M'.c3.sub r.c3) (sem_sub_fin M r)
    (sem_sub_fin M' r) ht0 ht1).2
  have d := hZ.dist
  have d' := hZ'.dist
  have f0 : (fun x => (cvx M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q x - r.r0 x) =
      fun x => (1 - t) * (M.q x - r.r0 x) + t * (M'.q x - r.r0 x) := by
    funext x; show (1 - t) * M.q x + t * M'.q x - r.r0 x = _; ring
  have f1 : (fun x => (cvx M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q1 x - r.r1 x) =
      fun x => (1 - t) * (M.q1 x - r.r1 x) + t * (M'.q1 x - r.r1 x) := by
    funext x; show (1 - t) * M.q1 x + t * M'.q1 x - r.r1 x = _; ring
  have f2 : (fun x => (cvx M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q2 x - r.r2 x) =
      fun x => (1 - t) * (M.q2 x - r.r2 x) + t * (M'.q2 x - r.r2 x) := by
    funext x; show (1 - t) * M.q2 x + t * M'.q2 x - r.r2 x = _; ring
  have f3 : (fun x => (cvx M M' hZ.hμ hZ.lb hZ'.lb ht0 ht1).q3 x - r.r3 x) =
      fun x => (1 - t) * (M.q3 x - r.r3 x) + t * (M'.q3 x - r.r3 x) := by
    funext x; show (1 - t) * M.q3 x + t * M'.q3 x - r.r3 x = _; ring
  unfold MedHs.dist2 Hsq at d d' ⊢
  rw [f0, f1, f2, f3]
  have hR : (1 - t) * R ^ 2 + t * R ^ 2 = R ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left d h1t, mul_le_mul_of_nonneg_left d' ht0]

/-- `‖q_t - q‖²_{H^s} = t² ‖q̃ - q‖²_{H^s}` -/
theorem diffN_cvx (M M' : MedHs σ) {μ t : ℝ} (hμ : 0 < μ) (lb : ∀ x, μ ≤ 1 + M.q x)
    (lb' : ∀ x, μ ≤ 1 + M'.q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    diffN M (cvx M M' hμ lb lb' ht0 ht1) = t ^ 2 * diffN M M' := by
  have g0 : (diffD3 M (cvx M M' hμ lb lb' ht0 ht1)).h0 = fun x => t * (diffD3 M M').h0 x := by
    funext x; show (1 - t) * M.q x + t * M'.q x - M.q x = t * (M'.q x - M.q x); ring
  have g1 : (diffD3 M (cvx M M' hμ lb lb' ht0 ht1)).h1 = fun x => t * (diffD3 M M').h1 x := by
    funext x; show (1 - t) * M.q1 x + t * M'.q1 x - M.q1 x = t * (M'.q1 x - M.q1 x); ring
  have g2 : (diffD3 M (cvx M M' hμ lb lb' ht0 ht1)).h2 = fun x => t * (diffD3 M M').h2 x := by
    funext x; show (1 - t) * M.q2 x + t * M'.q2 x - M.q2 x = t * (M'.q2 x - M.q2 x); ring
  have g3 : (diffD3 M (cvx M M' hμ lb lb' ht0 ht1)).h3 = fun x => t * (diffD3 M M').h3 x := by
    funext x; show (1 - t) * M.q3 x + t * M'.q3 x - M.q3 x = t * (M'.q3 x - M.q3 x); ring
  have hs : ∀ f : ℝ → ℝ, ∫ x in (0:ℝ)..1, (t * f x) ^ 2 = t ^ 2 * ∫ x in (0:ℝ)..1, f x ^ 2 :=
    fun f => by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
  have hc3 : Continuous (diffD3 M M').h3 := M'.c3.sub M.c3
  unfold diffN Hsq
  rw [g0, g1, g2, g3, hs, hs, hs, hs, Sem_smul σ hc3, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg t)]
  ring

end medium

end PaperVerify.IM2

#print axioms PaperVerify.IM2.cvx_InZ
#print axioms PaperVerify.IM2.diffN_cvx
