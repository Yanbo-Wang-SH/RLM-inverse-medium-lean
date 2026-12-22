import PaperVerify.IM2Consistent
import PaperVerify.IM2SharpAbs

/-! # lem:step for the impedance data (`H^s` class, `s = 3 + σ`)

One constrained update at band `(0,K]`, with (A1) from thm:sharp (`β = Cβ K^{-s}`) and (A2) from
cor:rem (`κ = 2 - 1/s`):
`‖v⁺ - q†‖₂ ≤ 2 Cs A ‖v - q†‖₂^κ + 2√2 Cs δ + 2 β M`.
The update enters only through "the objective at `v⁺` is at most the objective at `q†`"
(`q† ∈ Z` is feasible).  `objf y v w = DF(v)(w - v) + F(v) - y`, the norm is `Yn K`, the
penalty `α ‖w - v‖²_{H^s} = α · diffN v w`, and `M` is `Mb r R ≥ ‖q̃ - q‖_{H^s}` on the class. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

lemma DF_sub' (N : Med) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℝ) :
    DF N.q (fun x => f x - g x) k = DF N.q f k - DF N.q g k := by
  have hE : Continuous (Ef N.q k) := continuous_Ef (M := N)
  have i1 : IntervalIntegrable (fun t => (f t : ℂ) * Ef N.q k t) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hf).mul hE).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (g t : ℂ) * Ef N.q k t) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hg).mul hE).intervalIntegrable _ _
  simp only [DF]
  rw [← mul_sub, ← intervalIntegral.integral_sub i1 i2]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  show ((f t - g t : ℝ) : ℂ) * Ef N.q k t = (f t : ℂ) * Ef N.q k t - (g t : ℂ) * Ef N.q k t
  push_cast
  ring

/-- the function inside the norm of the objective: `DF(v)(w - v) + F(v) - y` -/
noncomputable def objf (y : ℝ → ℂ) (v w : Med) (k : ℝ) : ℂ :=
  DF v.q (hd v w) k + Fdat v.q k - y k

/-- `‖a - b‖_{L²(0,1)}` for two media -/
noncomputable def L2d (a b : Med) : ℝ := Real.sqrt (∫ x in (0:ℝ)..1, (a.q x - b.q x) ^ 2)

/-- a bound for the `H^s` diameter of the class -/
noncomputable def Mb {σ : ℝ} (r : RefS σ) (R : ℝ) : ℝ := Real.sqrt (4 * (2 * R ^ 2 + 2 * r.nsq))

lemma diffN_nonneg {σ : ℝ} (M M' : MedHs σ) : 0 ≤ diffN M M' := by
  unfold diffN Hsq
  linarith [int_sq_nonneg (diffD3 M M').h0, int_sq_nonneg (diffD3 M M').h1,
    int_sq_nonneg (diffD3 M M').h2, int_sq_nonneg (diffD3 M M').h3,
    (ENNReal.toReal_nonneg : 0 ≤ (PaperVerify.InterpFrac.Sem σ (diffD3 M M').h3 0 1).toReal)]

lemma diffN_le_Mb {σ μ R : ℝ} {r : RefS σ} {M M' : MedHs σ} (hZ : M.InZHs μ r R)
    (hZ' : M'.InZHs μ r R) : diffN M M' ≤ Mb r R ^ 2 := by
  have a := diffN_le M M'
  have b := M.nsq_le r
  have b' := M'.nsq_le r
  have c := hZ.dist
  have c' := hZ'.dist
  rw [Mb, Real.sq_sqrt (by have := r.nsq_nonneg; positivity)]
  linarith

lemma YAdm_Rem {M M' : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) (K : ℝ) :
    YAdm K (Rem M M') :=
  ⟨measurable_Rem (M := M) (M' := M'), integrableOn_Rem hZ hZ' K omg omg_meas omg_bounds⟩

/-- **lem:step** for the impedance data on the `H^s` class. -/
theorem step_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ A : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ A ∧ ∀ v vp z : MedHs σ, v.InZHs μ r R →
      vp.InZHs μ r R → z.InZHs μ r R → ∀ (y : ℝ → ℂ) (K δ α : ℝ), Measurable y → 1 ≤ K →
      0 ≤ δ → (∀ k ∈ Ioc 0 K, ‖y k - Fdat z.q k‖ ≤ δ) → 0 ≤ α →
      α ≤ (Cβ * K ^ (-(3 + σ)) / Cs) ^ 2 →
      Ysq K (objf y v.toMed vp.toMed) + α * diffN v vp ≤
        Ysq K (objf y v.toMed z.toMed) + α * diffN v z →
      L2d vp.toMed z.toMed ≤ 2 * Cs * A * L2d v.toMed z.toMed ^ (2 - 1 / (3 + σ)) +
        (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * K ^ (-(3 + σ))) * Mb r R) := by
  obtain ⟨Cs0, Cβ, hCs0, hCβ, HS⟩ := thm_sharp_Hs_DF (R := R) hσ hμ r
  obtain ⟨A0, hA0, HR⟩ := cor_rem_Hs (R := R) hσ hμ r
  refine ⟨Cs0 + 1, Cβ, Real.sqrt A0, by linarith, hCβ, Real.sqrt_nonneg _, ?_⟩
  intro v vp z hv hvp hz y K δ α hy hK hδ hnoise hα0 hα hmin
  have hK0 : 0 < K := by linarith
  have hv1 : v.InZ μ (QrS r R) := MedHs.InZHs.toInZ v hσ hv
  have hvp1 : vp.InZ μ (QrS r R) := MedHs.InZHs.toInZ vp hσ hvp
  have hz1 : z.InZ μ (QrS r R) := MedHs.InZHs.toInZ z hσ hz
  obtain ⟨β, hβ, hβ0⟩ : ∃ β : ℝ, β = Cβ * K ^ (-(3 + σ)) ∧ 0 ≤ β :=
    ⟨_, rfl, mul_nonneg hCβ (Real.rpow_nonneg hK0.le _)⟩
  rw [← hβ] at hα ⊢
  have hMb0 : 0 ≤ Mb r R := Real.sqrt_nonneg _
  -- admissibility
  have an : YAdm K (fun k => y k - Fdat z.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat z.toMed)) hnoise
  have aRz : YAdm K (Rem v.toMed z.toMed) := YAdm_Rem hv1 hz1 K
  have aRp : YAdm K (Rem v.toMed vp.toMed) := YAdm_Rem hv1 hvp1 K
  have ez : objf y v.toMed z.toMed =
      fun k => -(Rem v.toMed z.toMed k) - (y k - Fdat z.q k) := by
    funext k; simp only [objf, Rem]; ring
  have ep : objf y v.toMed vp.toMed = fun k =>
      ((Fdat vp.q k - Fdat z.q k) - Rem v.toMed vp.toMed k) - (y k - Fdat z.q k) := by
    funext k; simp only [objf, Rem]; ring
  have az : YAdm K (objf y v.toMed z.toMed) := by rw [ez]; exact aRz.neg.sub an
  have ap : YAdm K (objf y v.toMed vp.toMed) := by
    rw [ep]; exact ((YAdm_Fdiff hz1 hvp1 K).sub aRp).sub an
  -- `‖objective at z‖ ≤ √A ε^κ + √2 δ`
  have hX0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, (z.q x - v.q x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hRem : Yn K (Rem v.toMed z.toMed) ≤
      Real.sqrt A0 * L2d v.toMed z.toMed ^ (2 - 1 / (3 + σ)) := by
    have h := HR v z hv hz K
    have eX : ∫ x in (0:ℝ)..1, (v.q x - z.q x) ^ 2 = ∫ x in Ioc (0:ℝ) 1, (z.q x - v.q x) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
    rw [L2d, eX, ← sqrt_rpow hX0, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt h
  have hYz : Yn K (objf y v.toMed z.toMed) ≤
      Real.sqrt A0 * L2d v.toMed z.toMed ^ (2 - 1 / (3 + σ)) + Real.sqrt 2 * δ := by
    rw [ez]
    have e : Yn K (fun k => -(Rem v.toMed z.toMed k)) = Yn K (Rem v.toMed z.toMed) := by
      rw [Yn, Ysq_neg]; rfl
    have h := Yn_sub_le aRz.neg an
    rw [e] at h
    exact h.trans (add_le_add hRem (Yn_le_of_bound hδ hnoise))
  -- minimality
  have hYp : Yn K (objf y v.toMed vp.toMed) ≤
      Yn K (objf y v.toMed z.toMed) + Real.sqrt α * Mb r R := by
    have h1 : Ysq K (objf y v.toMed vp.toMed) ≤
        Ysq K (objf y v.toMed z.toMed) + α * Mb r R ^ 2 := by
      have d1 := diffN_nonneg v vp
      have d2 := diffN_le_Mb hv hz
      nlinarith [mul_nonneg hα0 d1, mul_le_mul_of_nonneg_left d2 hα0]
    have h2 : Ysq K (objf y v.toMed z.toMed) + α * Mb r R ^ 2 ≤
        (Yn K (objf y v.toMed z.toMed) + Real.sqrt α * Mb r R) ^ 2 := by
      have e1 := Yn_sq K (objf y v.toMed z.toMed)
      have e2 := Real.sq_sqrt hα0
      have e3 : 0 ≤ Yn K (objf y v.toMed z.toMed) * (Real.sqrt α * Mb r R) :=
        mul_nonneg (Yn_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) hMb0)
      nlinarith
    have h3 := Real.sqrt_le_sqrt (h1.trans h2)
    rwa [Real.sqrt_sq (add_nonneg (Yn_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) hMb0))] at h3
  -- `DF(v)(v⁺ - z)`
  have eu : (fun k => DF v.q (fun x => vp.q x - z.q x) k) =
      fun k => objf y v.toMed vp.toMed k - objf y v.toMed z.toMed k := by
    funext k
    have e1 : (fun x => vp.q x - z.q x) = fun x => hd v.toMed vp.toMed x - hd v.toMed z.toMed x := by
      funext x; simp only [hd]; ring
    rw [e1, DF_sub' v.toMed (continuous_hd v.toMed vp.toMed) (continuous_hd v.toMed z.toMed) k]
    simp only [objf]; ring
  have au : YAdm K (fun k => DF v.q (fun x => vp.q x - z.q x) k) := by rw [eu]; exact ap.sub az
  have hYu : Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) ≤
      Yn K (objf y v.toMed vp.toMed) + Yn K (objf y v.toMed z.toMed) := by
    rw [eu]; exact Yn_sub_le ap az
  -- (A1)
  have hA1 := HS v hv (diffD3 z vp) (vp.qc.sub z.qc)
    (fun t ht => by simp [diffD3, z.h0 t ht, vp.h0 t ht]) (diff_fin z vp).1 K hK
  have hband : Real.sqrt (∫ k in (1:ℝ)..K, ‖DF v.q (diffD3 z vp).h0 k‖ ^ 2 / k ^ 2) ≤
      Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) :=
    Real.sqrt_le_sqrt (band_le_Ysq au hK)
  have hdN : Real.sqrt (diffN z vp) ≤ Mb r R := by
    have := Real.sqrt_le_sqrt (diffN_le_Mb hz hvp)
    rwa [Real.sqrt_sq hMb0] at this
  have hsα : (Cs0 + 1) * Real.sqrt α ≤ β := by
    have h1 : Real.sqrt α ≤ β / (Cs0 + 1) := by
      have := Real.sqrt_le_sqrt hα
      rwa [Real.sqrt_sq (div_nonneg hβ0 (by linarith))] at this
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hL : L2d vp.toMed z.toMed ≤ Cs0 * Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) +
      β * Mb r R := by
    calc L2d vp.toMed z.toMed
        ≤ Cs0 * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF v.q (diffD3 z vp).h0 k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(3 + σ)) * Real.sqrt (Hsq σ (diffD3 z vp).h0 (diffD3 z vp).h1
            (diffD3 z vp).h2 (diffD3 z vp).h3) := hA1
      _ ≤ _ := by
          rw [← hβ]
          exact add_le_add (mul_le_mul_of_nonneg_left hband hCs0)
            (mul_le_mul_of_nonneg_left hdN hβ0)
  have hYu0 := Yn_nonneg K (fun k => DF v.q (fun x => vp.q x - z.q x) k)
  have t1 : (Cs0 + 1) * Real.sqrt α * Mb r R ≤ β * Mb r R :=
    mul_le_mul_of_nonneg_right hsα hMb0
  have t2 : Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) ≤
      2 * (Real.sqrt A0 * L2d v.toMed z.toMed ^ (2 - 1 / (3 + σ)) + Real.sqrt 2 * δ) +
        Real.sqrt α * Mb r R := by linarith
  have t3 : Cs0 * Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) ≤
      (Cs0 + 1) * (2 * (Real.sqrt A0 * L2d v.toMed z.toMed ^ (2 - 1 / (3 + σ)) + Real.sqrt 2 * δ) +
        Real.sqrt α * Mb r R) :=
    (mul_le_mul_of_nonneg_right (by linarith) hYu0).trans
      (mul_le_mul_of_nonneg_left t2 (by linarith))
  calc L2d vp.toMed z.toMed ≤ _ := hL
    _ ≤ (Cs0 + 1) * (2 * (Real.sqrt A0 * L2d v.toMed z.toMed ^ (2 - 1 / (3 + σ)) +
          Real.sqrt 2 * δ) + Real.sqrt α * Mb r R) + β * Mb r R := add_le_add t3 le_rfl
    _ ≤ _ := by nlinarith

end PaperVerify.IM2

#print axioms PaperVerify.IM2.step_Hs
