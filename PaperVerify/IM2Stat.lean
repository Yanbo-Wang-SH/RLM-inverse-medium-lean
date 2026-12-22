import PaperVerify.IM2Yip
import PaperVerify.IM2Step

/-! # prop:stat — fixed points of the update (`H^s` class, `s = 3 + σ`)

Let `q ∈ Z` satisfy the variational inequality `⟨F_K(q) - y, DF_K(q)(q† - q)⟩_{Y_K} ≥ 0`
(the first-order condition at a fixed point of the update, tested with `v = q†`).
If `2 C_R Cs' ‖q - q†‖_{H¹} ≤ 1`, then
`‖q - q†‖₂ ≤ 4√2 Cs' δ + (5/2) Cβ' K^{-s} ‖q - q†‖_{H^s}`.
`C_R = √(cRem)` is the constant of thm:rem, `Cs', Cβ'` those of the two-point thm:sharp.
The derivation of the variational inequality from minimality (convexity of `Z`) is not
formalized; it is a hypothesis here. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- the arithmetic of prop:stat -/
theorem stat_arith {E η Rn x B Cs CR H1 : ℝ} (hE : 0 ≤ E) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hCs : 0 < Cs) (hCR : 0 ≤ CR) (hH1 : 0 ≤ H1)
    (h1 : E ^ 2 ≤ η * E + E * Rn + η * Rn) (h2 : Rn ≤ CR * H1 * x) (h3 : x ≤ Cs * E + B)
    (h4 : 2 * CR * Cs * H1 ≤ 1) : x ≤ 4 * Cs * η + 5 / 2 * B := by
  have hCH : 0 ≤ CR * H1 := mul_nonneg hCR hH1
  have a : CR * H1 * Cs ≤ 1 / 2 := by linarith
  have b : CR * H1 ≤ 1 / (2 * Cs) := by rw [le_div_iff₀ (by positivity)]; linarith
  have c1 : CR * H1 * x ≤ CR * H1 * (Cs * E + B) := mul_le_mul_of_nonneg_left h3 hCH
  have c2 : CR * H1 * Cs * E ≤ 1 / 2 * E := mul_le_mul_of_nonneg_right a hE
  have c3 : CR * H1 * B ≤ 1 / (2 * Cs) * B := mul_le_mul_of_nonneg_right b hB
  obtain ⟨θ, hθ, hθ0⟩ : ∃ θ : ℝ, θ = 1 / (2 * Cs) * B ∧ 0 ≤ θ := ⟨_, rfl, by positivity⟩
  have hRn : Rn ≤ E / 2 + θ := by rw [hθ]; linarith
  have d1 : E * Rn ≤ E * (E / 2 + θ) := mul_le_mul_of_nonneg_left hRn hE
  have d2 : η * Rn ≤ η * (E / 2 + θ) := mul_le_mul_of_nonneg_left hRn hη
  have key : E ^ 2 ≤ 3 * η * E + 2 * θ * E + 2 * η * θ := by nlinarith
  have hE4 : E ≤ 4 * η + 3 * θ := by
    by_contra hcon
    rw [not_le] at hcon
    have hEpos : 0 < E := lt_of_le_of_lt (by positivity) hcon
    have g1 : E * (4 * η + 3 * θ) < E * E := mul_lt_mul_of_pos_left hcon hEpos
    have g2 : (η + θ) * (4 * η + 3 * θ) ≤ (η + θ) * E :=
      mul_le_mul_of_nonneg_left hcon.le (by positivity)
    nlinarith [mul_nonneg hη hθ0, sq_nonneg η, sq_nonneg θ]
  have hCθ : Cs * θ = B / 2 := by rw [hθ]; field_simp
  have f1 : Cs * E ≤ Cs * (4 * η + 3 * θ) := mul_le_mul_of_nonneg_left hE4 hCs.le
  nlinarith

/-- **prop:stat** (`s = 3 + σ`), with the variational inequality as hypothesis. -/
theorem prop_stat_Hs {σ μ R : ℝ} (hσ : 1/2 < σ) (hμ : 0 < μ) (r : RefS σ) :
    ∃ Cs Cβ CR : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ CR ∧ ∀ Md M : MedHs σ, Md.InZHs μ r R →
      M.InZHs μ r R → ∀ (y : ℝ → ℂ) (K δ : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) →
      0 ≤ Yip K (fun k => Fdat M.q k - y k) (fun k => DF M.q (hd M.toMed Md.toMed) k) →
      2 * CR * Cs * Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) ≤ 1 →
      L2d M.toMed Md.toMed ≤ 4 * Real.sqrt 2 * Cs * δ +
        5 / 2 * (Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M)) := by
  obtain ⟨Cs0, Cβ, hCs0, hCβ, HS⟩ := thm_sharp_Hs_diff (R := R) hσ hμ r
  refine ⟨Cs0 + 1, Cβ, Real.sqrt (cRem μ (QrS r R)), by linarith, hCβ, Real.sqrt_nonneg _, ?_⟩
  intro Md M hZd hZ y K δ hy hK hδ hnoise hVI hH1
  have hK0 : 0 < K := by linarith
  have hd1 : Md.InZ μ (QrS r R) := MedHs.InZHs.toInZ Md hσ hZd
  have hv1 : M.InZ μ (QrS r R) := MedHs.InZHs.toInZ M hσ hZ
  have hC : 0 ≤ cRem μ (QrS r R) := by
    obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1', hNn⟩ := consts_nonneg hv1 hd1
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hc0 : 0 < c0 μ (QrS r R) := lt_min hμ (by positivity)
    unfold cRem cLow cSmall cLarge; positivity
  -- the three functions
  have ae : YAdm K (fun k => Fdat M.q k - Fdat Md.q k) := YAdm_Fdiff hd1 hv1 K
  have aξ : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have aR : YAdm K (Rem M.toMed Md.toMed) := YAdm_Rem hv1 hd1 K
  have e1 : (fun k => Fdat M.q k - y k) =
      fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
  have e2 : (fun k => DF M.q (hd M.toMed Md.toMed) k) =
      fun k => -(Fdat M.q k - Fdat Md.q k) - Rem M.toMed Md.toMed k := by
    funext k; simp only [Rem]; ring
  rw [e1, e2, Yip_expand ae aξ aR] at hVI
  have b1 := abs_le.1 (abs_Yip_le ae aR)
  have b2 := abs_le.1 (abs_Yip_le aξ ae)
  have b3 := abs_le.1 (abs_Yip_le aξ aR)
  have hξ : Yn K (fun k => y k - Fdat Md.q k) ≤ Real.sqrt 2 * δ := Yn_le_of_bound hδ hnoise
  have hE0 := Yn_nonneg K (fun k => Fdat M.q k - Fdat Md.q k)
  have hR0 := Yn_nonneg K (Rem M.toMed Md.toMed)
  have hξ0 := Yn_nonneg K (fun k => y k - Fdat Md.q k)
  have hEsq := Yn_sq K (fun k => Fdat M.q k - Fdat Md.q k)
  have h1 : Yn K (fun k => Fdat M.q k - Fdat Md.q k) ^ 2 ≤
      Real.sqrt 2 * δ * Yn K (fun k => Fdat M.q k - Fdat Md.q k) +
        Yn K (fun k => Fdat M.q k - Fdat Md.q k) * Yn K (Rem M.toMed Md.toMed) +
        Real.sqrt 2 * δ * Yn K (Rem M.toMed Md.toMed) := by
    have t1 := mul_le_mul_of_nonneg_right hξ hE0
    have t2 := mul_le_mul_of_nonneg_right hξ hR0
    nlinarith [b1.1, b2.2, b3.2]
  -- thm:rem
  have hrem := (thm_rem M.toMed Md.toMed hv1 hd1 K).2
  have hX0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hD0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have eX : L2d M.toMed Md.toMed = Real.sqrt (∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) := by
    rw [L2d, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
  have h2 : Yn K (Rem M.toMed Md.toMed) ≤ Real.sqrt (cRem μ (QrS r R)) *
      Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) * L2d M.toMed Md.toMed := by
    rw [eX, mul_assoc, ← Real.sqrt_mul (add_nonneg hX0 hD0), ← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hrem
  -- thm:sharp (two-point)
  have h3 : L2d M.toMed Md.toMed ≤ (Cs0 + 1) * Yn K (fun k => Fdat M.q k - Fdat Md.q k) +
      Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M) := by
    have h := HS Md M hZd hZ K hK
    have hb : Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M.q k - Fdat Md.q k‖ ^ 2 / k ^ 2) ≤
        Yn K (fun k => Fdat M.q k - Fdat Md.q k) := Real.sqrt_le_sqrt (band_le_Ysq ae hK)
    have t := mul_le_mul_of_nonneg_left hb hCs0
    show Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2) ≤ _
    nlinarith
  have hB0 : 0 ≤ Cβ * K ^ (-(3 + σ)) * Real.sqrt (diffN Md M) :=
    mul_nonneg (mul_nonneg hCβ (Real.rpow_nonneg hK0.le _)) (Real.sqrt_nonneg _)
  have hfin := stat_arith hE0 (mul_nonneg (Real.sqrt_nonneg 2) hδ) hB0
    (by linarith : (0:ℝ) < Cs0 + 1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h1 h2 h3 hH1
  calc L2d M.toMed Md.toMed ≤ _ := hfin
    _ = _ := by ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.prop_stat_Hs
