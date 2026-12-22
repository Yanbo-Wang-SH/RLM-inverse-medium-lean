import PaperVerify.IM2CompactW1

/-! # the Slobodeckij seminorm for measurable functions

The subadditivity, convexity and scaling of `[·]²_σ` with `Measurable` in place of `Continuous`
(generated from the continuous versions), and lower semicontinuity under a.e. convergence. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma kernel_measM {g : ℝ → ℝ} (hg : Measurable g) (σ : ℝ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / |p.1 - p.2| ^ (1 + 2 * σ)) := by
  apply Measurable.ennreal_ofReal
  exact (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).pow_const 2).div
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _)


/-- `[g - h]²_σ ≤ 2[g]²_σ + 2[h]²_σ` -/
lemma Sem_sub_leM (σ : ℝ) {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h) (a b : ℝ) :
    Sem σ (fun x => g x - h x) a b ≤ 2 * Sem σ g a b + 2 * Sem σ h a b := by
  have mi : ∀ {f : ℝ → ℝ}, Measurable f → Measurable fun x => ∫⁻ y in Ioc a b,
      ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := fun hf => by
    have := (kernel_measM hf σ).lintegral_prod_right' (ν := volume.restrict (Ioc a b))
    exact this
  have my : ∀ {f : ℝ → ℝ}, Measurable f → ∀ x, Measurable fun y =>
      ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := fun hf x => by
    exact (((measurable_const.sub hf).pow_const 2).div
      ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.pow_const _)).ennreal_ofReal
  have pt : ∀ x y, ENNReal.ofReal ((g x - h x - (g y - h y)) ^ 2 / |x - y| ^ (1 + 2 * σ)) ≤
      2 * ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) +
        2 * ENNReal.ofReal ((h x - h y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
    intro x y
    have hd : 0 ≤ |x - y| ^ (1 + 2 * σ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hd
    have e : g x - h x - (g y - h y) = (g x - g y) - (h x - h y) := by ring
    rw [e]
    have := sq_nonneg ((g x - g y) + (h x - h y))
    have e2 : ((g x - g y) - (h x - h y)) ^ 2 + ((g x - g y) + (h x - h y)) ^ 2 =
      2 * (g x - g y) ^ 2 + 2 * (h x - h y) ^ 2 := by ring
    linarith
  unfold Sem
  calc ∫⁻ x in Ioc a b, ∫⁻ y in Ioc a b,
        ENNReal.ofReal ((g x - h x - (g y - h y)) ^ 2 / |x - y| ^ (1 + 2 * σ))
      ≤ ∫⁻ x in Ioc a b, ((2 * ∫⁻ y in Ioc a b, ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))) +
          2 * ∫⁻ y in Ioc a b, ENNReal.ofReal ((h x - h y) ^ 2 / |x - y| ^ (1 + 2 * σ))) := by
        refine lintegral_mono fun x => ?_
        refine (lintegral_mono fun y => pt x y).trans (le_of_eq ?_)
        rw [lintegral_add_left ((my hg x).const_mul 2), lintegral_const_mul _ (my hg x),
          lintegral_const_mul _ (my hh x)]
    _ = _ := by
        rw [lintegral_add_left ((mi hg).const_mul 2), lintegral_const_mul _ (mi hg),
          lintegral_const_mul _ (mi hh)]

lemma Sem_add_leM (σ : ℝ) {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h) (a b : ℝ) :
    Sem σ (fun x => g x + h x) a b ≤ 2 * Sem σ g a b + 2 * Sem σ h a b := by
  have := Sem_sub_leM σ (h := fun x => -h x) hg hh.neg a b
  simp only [sub_neg_eq_add] at this
  rwa [Sem_neg] at this

/-- `[f + g]² ≤ 2[f]² + 2[g]²` for the real parts, finite case -/
lemma Sem_toReal_leM {σ : ℝ} {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (fg : Sem σ g 0 1 ≠ ⊤) (fh : Sem σ h 0 1 ≠ ⊤) {F : ℝ → ℝ} (hF : ∀ x, F x = g x + h x) :
    Sem σ F 0 1 ≠ ⊤ ∧ (Sem σ F 0 1).toReal ≤ 2 * (Sem σ g 0 1).toReal + 2 * (Sem σ h 0 1).toReal := by
  have eF : F = fun x => g x + h x := funext hF
  subst eF
  have h1 := Sem_add_leM σ hg hh 0 1
  have hfin : 2 * Sem σ g 0 1 + 2 * Sem σ h 0 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) fg, ENNReal.mul_ne_top (by norm_num) fh⟩
  refine ⟨ne_top_of_le_ne_top hfin h1, ?_⟩
  have := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) fg) (ENNReal.mul_ne_top (by norm_num) fh),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

section sem

variable {σ : ℝ} {g h : ℝ → ℝ}

lemma sem_miM (hf : Measurable g) (σ a b : ℝ) : Measurable fun x => ∫⁻ y in Ioc a b,
    ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) :=
  (kernel_measM hf σ).lintegral_prod_right' (ν := volume.restrict (Ioc a b))

lemma sem_myM (hf : Measurable g) (σ x : ℝ) : Measurable fun y =>
    ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) :=
  (((measurable_const.sub hf).pow_const 2).div
    ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.pow_const _)).ennreal_ofReal

/-- convexity of `[·]²_σ` -/
lemma Sem_convexM (σ : ℝ) (hg : Measurable g) (hh : Measurable h) {t : ℝ} (ht0 : 0 ≤ t)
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
        rw [lintegral_add_left ((sem_myM hg σ x).const_mul _), lintegral_const_mul _ (sem_myM hg σ x),
          lintegral_const_mul _ (sem_myM hh σ x)]
    _ = _ := by
        rw [lintegral_add_left ((sem_miM hg σ a b).const_mul _),
          lintegral_const_mul _ (sem_miM hg σ a b), lintegral_const_mul _ (sem_miM hh σ a b)]

lemma Sem_convex_toRealM (hg : Measurable g) (hh : Measurable h) (fg : Sem σ g 0 1 ≠ ⊤)
    (fh : Sem σ h 0 1 ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Sem σ (fun x => (1 - t) * g x + t * h x) 0 1 ≠ ⊤ ∧
      (Sem σ (fun x => (1 - t) * g x + t * h x) 0 1).toReal ≤
        (1 - t) * (Sem σ g 0 1).toReal + t * (Sem σ h 0 1).toReal := by
  have h1 := Sem_convexM σ hg hh ht0 ht1 0 1
  have f1 : ENNReal.ofReal (1 - t) * Sem σ g 0 1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fg
  have f2 : ENNReal.ofReal t * Sem σ h 0 1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fh
  have hfin : ENNReal.ofReal (1 - t) * Sem σ g 0 1 + ENNReal.ofReal t * Sem σ h 0 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨f1, f2⟩
  refine ⟨ne_top_of_le_ne_top hfin h1, ?_⟩
  have := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_add f1 f2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0] at this

/-- homogeneity of `[·]²_σ` -/
lemma Sem_smulM (σ : ℝ) (hg : Measurable g) (t a b : ℝ) :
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
    fun x => lintegral_const_mul _ (sem_myM hg σ x)
  unfold Sem
  simp only [pt, inner]
  exact lintegral_const_mul _ (sem_miM hg σ a b)

end sem

/-- lower semicontinuity of `[·]²_σ` under a.e. convergence -/
theorem Sem_lsc_ae {σ : ℝ} {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    Sem σ G 0 1 ≤ liminf (fun n => Sem σ (g n) 0 1) atTop := by
  have hk : ∀ x y, Tendsto (fun n => g n x) atTop (𝓝 (G x)) →
      Tendsto (fun n => g n y) atTop (𝓝 (G y)) →
      Tendsto (fun n => ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop
        (𝓝 (ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ)))) := fun x y hx hy =>
    (ENNReal.continuous_ofReal.tendsto _).comp (((hx.sub hy).pow 2).div_const _)
  have hinner : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)),
      ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ)) ≤
        liminf (fun n => ∫⁻ y in Ioc (0:ℝ) 1,
          ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop := by
    filter_upwards [hlim] with x hx
    calc ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ))
        ≤ ∫⁻ y in Ioc (0:ℝ) 1, liminf (fun n =>
            ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop :=
          lintegral_mono_ae (hlim.mono fun y hy => le_of_eq (hk x y hx hy).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le fun n => sem_myM (hg n) σ x
  unfold Sem
  calc ∫⁻ x in Ioc (0:ℝ) 1, ∫⁻ y in Ioc (0:ℝ) 1,
        ENNReal.ofReal ((G x - G y) ^ 2 / |x - y| ^ (1 + 2 * σ))
      ≤ ∫⁻ x in Ioc (0:ℝ) 1, liminf (fun n => ∫⁻ y in Ioc (0:ℝ) 1,
          ENNReal.ofReal ((g n x - g n y) ^ 2 / |x - y| ^ (1 + 2 * σ))) atTop :=
        lintegral_mono_ae hinner
    _ ≤ _ := lintegral_liminf_le fun n => sem_miM (hg n) σ 0 1

end PaperVerify.IM2

#print axioms PaperVerify.IM2.Sem_toReal_leM
#print axioms PaperVerify.IM2.Sem_convex_toRealM
#print axioms PaperVerify.IM2.Sem_lsc_ae
