import PaperVerify.RLMLsPhys

/-! # thm:global / thm:sharp — change of variables for a general travel time

A "clock" is a continuous positive speed `ρ` equal to `1` outside `(0,1)`; `r(x) = ∫₀ˣ ρ` is the
associated travel time, `S = r(1)`, `X = r⁻¹`.  For a medium, `ρ = ν` gives `Med.tau`; for two
media, `ρ = (ν + ν̃)/2` gives the mean travel time `r = (τ + τ̃)/2` of thm:global, Step 1.
The proofs are those of `Med.tau`, `Med.X`, `Med.integral_tau` with `ν` replaced by `ρ`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- a continuous positive speed, equal to `1` outside `(0,1)` -/
structure Clock where
  ρ : ℝ → ℝ
  hc : Continuous ρ
  hpos : ∀ x, 0 < ρ x
  h1 : ∀ x, x ∉ Ioo (0:ℝ) 1 → ρ x = 1

namespace Clock

variable (C : Clock)

/-- the travel time `τ(x) = ∫₀ˣ ν` -/
noncomputable def r (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, C.ρ t

/-- `T₁ = τ(1)` -/
noncomputable def S : ℝ := C.r 1

lemma hasDerivAt_r (x : ℝ) : HasDerivAt C.r (C.ρ x) x :=
  (C.hc.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma r_strictMono : StrictMono C.r :=
  strictMono_of_hasDerivAt_pos C.hasDerivAt_r C.hpos

lemma r_continuous : Continuous C.r :=
  continuous_iff_continuousAt.2 fun x => (C.hasDerivAt_r x).continuousAt

lemma r_zero : C.r 0 = 0 := by simp [r]

lemma r_of_nonpos {x : ℝ} (hx : x ≤ 0) : C.r x = x := by
  simp only [r]
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge hx] at ht
    exact C.h1 _ fun h => by linarith [h.1, ht.2]

lemma S_pos : 0 < C.S := by
  have := C.r_strictMono (show (0:ℝ) < 1 by norm_num)
  rwa [C.r_zero] at this

lemma r_of_ge {x : ℝ} (hx : 1 ≤ x) : C.r x = C.S + (x - 1) := by
  simp only [r, S]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (C.hc.intervalIntegrable _ _) (C.hc.intervalIntegrable _ _)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le hx] at ht
    exact C.h1 _ fun h => by linarith [h.2, ht.1]

lemma r_surjective : Function.Surjective C.r := by
  intro s
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨s, C.r_of_nonpos hs⟩
  rcases le_or_gt C.S s with hT | hT
  · exact ⟨s - C.S + 1, by rw [C.r_of_ge (by linarith)]; ring⟩
  · have h := intermediate_value_Icc (zero_le_one' ℝ) C.r_continuous.continuousOn
      (show s ∈ Icc (C.r 0) (C.r 1) from ⟨by rw [C.r_zero]; exact hs.le, hT.le⟩)
    obtain ⟨x, -, hx⟩ := h
    exact ⟨x, hx⟩

/-- `τ` as an order isomorphism -/
noncomputable def rIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective C.r C.r_strictMono C.r_surjective

/-- the inverse `X = τ⁻¹` -/
noncomputable def X (s : ℝ) : ℝ := C.rIso.symm s

lemma r_X (s : ℝ) : C.r (C.X s) = s := C.rIso.apply_symm_apply s

lemma X_r (x : ℝ) : C.X (C.r x) = x := C.rIso.symm_apply_apply x

lemma X_continuous : Continuous C.X := C.rIso.symm.continuous

lemma X_strictMono : StrictMono C.X := C.rIso.symm.strictMono

lemma hasDerivAt_X (s : ℝ) : HasDerivAt C.X (C.ρ (C.X s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse C.X_continuous.continuousAt (C.hasDerivAt_r (C.X s))
    (C.hpos _).ne' (Eventually.of_forall C.r_X)

lemma X_zero : C.X 0 = 0 := by
  have := C.X_r 0; rwa [C.r_zero] at this
lemma X_S : C.X C.S = 1 := by rw [S, C.X_r]

lemma X_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 C.S) : C.X s ∈ Ioo (0:ℝ) 1 := by
  constructor
  · have := C.X_strictMono hs.1; rwa [C.X_zero] at this
  · have := C.X_strictMono hs.2; rwa [C.X_S] at this

/-- change of variables `x = X(s)` -/
lemma integral_r {G : ℝ → ℂ} (hG : Continuous G) :
    ∫ x in (0:ℝ)..1, G (C.r x) * (C.ρ x : ℂ) = ∫ s in (0:ℝ)..C.S, G s := by
  have hc1 : Continuous fun x => G (C.r x) * (C.ρ x : ℂ) :=
    (hG.comp C.r_continuous).mul (Complex.continuous_ofReal.comp C.hc)
  have hi1 : IntervalIntegrable (fun x => G (C.r x) * (C.ρ x : ℂ)) volume 0 1 :=
    hc1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable G volume 0 C.S := hG.intervalIntegrable _ _
  have hre := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := C.r)
    (f' := fun x => C.ρ x) (g := fun s => (G s).re) (fun x _ => C.hasDerivAt_r x)
    C.hc.continuousOn (Complex.continuous_re.comp hG)
  have him := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := C.r)
    (f' := fun x => C.ρ x) (g := fun s => (G s).im) (fun x _ => C.hasDerivAt_r x)
    C.hc.continuousOn (Complex.continuous_im.comp hG)
  rw [C.r_zero, show C.r 1 = C.S from rfl] at hre him
  apply Complex.ext
  · have e1 := (Complex.reCLM.intervalIntegral_comp_comm hi1)
    have e2 := (Complex.reCLM.intervalIntegral_comp_comm hi2)
    simp only [Complex.reCLM_apply] at e1 e2
    rw [← e1, ← e2, ← hre]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.re_mul_ofReal]
  · have e1 := (Complex.imCLM.intervalIntegral_comp_comm hi1)
    have e2 := (Complex.imCLM.intervalIntegral_comp_comm hi2)
    simp only [Complex.imCLM_apply] at e1 e2
    rw [← e1, ← e2, ← him]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.im_mul_ofReal]

/-- change of variables, real integrands -/
lemma integral_r_real {G : ℝ → ℝ} (hG : Continuous G) :
    ∫ x in (0:ℝ)..1, G (C.r x) * C.ρ x = ∫ s in (0:ℝ)..C.S, G s := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := C.r)
    (f' := fun x => C.ρ x) (g := G) (fun x _ => C.hasDerivAt_r x) C.hc.continuousOn hG
  rw [C.r_zero, show C.r 1 = C.S from rfl] at h
  rw [← h]; rfl

lemma X_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 C.S) : C.X s ∈ Icc (0:ℝ) 1 := by
  constructor
  · have := C.X_strictMono.monotone hs.1; rwa [C.X_zero] at this
  · have := C.X_strictMono.monotone hs.2; rwa [C.X_S] at this

lemma r_mem_Icc {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C.r x ∈ Icc 0 C.S := by
  constructor
  · have := C.r_strictMono.monotone hx.1; rwa [C.r_zero] at this
  · exact C.r_strictMono.monotone hx.2

lemma X_not_mem_Ioo {s : ℝ} (hs : s ∉ Ioo 0 C.S) : C.X s ∉ Ioo (0:ℝ) 1 := by
  intro hx
  apply hs
  have h1 := C.r_strictMono hx.1
  have h2 := C.r_strictMono hx.2
  rw [C.r_X, C.r_zero] at h1
  rw [C.r_X] at h2
  exact ⟨h1, h2⟩

end Clock

end PaperVerify.IM2
