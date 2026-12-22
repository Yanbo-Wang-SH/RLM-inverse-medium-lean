import PaperVerify.IM2Simple
import PaperVerify.IM2Stat
import PaperVerify.IM2SharpH4

/-! # lem:step, thm:main, thm:simple, cor:consistent, prop:stat for the `H⁴` class

The `s = 4` versions of `step_Hs`, `thm_main_Hs`, `thm_simple_Hs`, `cor_consistent_Hs`,
`cor_consistent_min_Hs`, `prop_stat_Hs`: same proofs with `MedH4`, `Ref4`, `InZH4`,
`‖h‖²_{H⁴} = (diffData · ·).N4`, (A1) from `thm_sharp_H4_DF`, (A2) from `cor_rem_H4`
(`κ = 7/4`), the two-point estimate from `thm_sharp_H4_diff`. -/

open MeasureTheory Set

namespace PaperVerify.IM2

open PaperVerify.RLM

/-- a bound for the `H⁴` diameter of the class -/
noncomputable def Mb4 (r : Ref4) (R : ℝ) : ℝ := Real.sqrt (4 * (2 * R ^ 2 + 2 * r.nsq))

lemma Ref4_nsq_nonneg (r : Ref4) : 0 ≤ r.nsq := by
  unfold Ref4.nsq H4sq
  linarith [int_sq_nonneg r.r0, int_sq_nonneg r.r1, int_sq_nonneg r.r2, int_sq_nonneg r.r3,
    int_sq_nonneg r.r4]

lemma N4_nonneg4 (M M' : MedH4) : 0 ≤ (diffData M M').N4 := by
  unfold PaperVerify.Interp.Data.N4
  linarith [int_sq_nonneg (diffData M M').h0, int_sq_nonneg (diffData M M').h1,
    int_sq_nonneg (diffData M M').h2, int_sq_nonneg (diffData M M').h3,
    int_sq_nonneg (diffData M M').h4]

lemma N4_le_Mb4 {μ R : ℝ} {r : Ref4} {M M' : MedH4} (hZ : M.InZH4 μ r R)
    (hZ' : M'.InZH4 μ r R) : (diffData M M').N4 ≤ Mb4 r R ^ 2 := by
  have a := diffData_N4 M M'
  have b := M.nsq_le r
  have b' := M'.nsq_le r
  have c := hZ.dist
  have c' := hZ'.dist
  rw [Mb4, Real.sq_sqrt (by have := Ref4_nsq_nonneg r; positivity)]
  linarith

/-- **lem:step** for the impedance data on the `H^s` class. -/
theorem step_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ A : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ A ∧ ∀ v vp z : MedH4, v.InZH4 μ r R →
      vp.InZH4 μ r R → z.InZH4 μ r R → ∀ (y : ℝ → ℂ) (K δ α : ℝ), Measurable y → 1 ≤ K →
      0 ≤ δ → (∀ k ∈ Ioc 0 K, ‖y k - Fdat z.q k‖ ≤ δ) → 0 ≤ α →
      α ≤ (Cβ * K ^ (-(4:ℝ)) / Cs) ^ 2 →
      Ysq K (objf y v.toMed vp.toMed) + α * (diffData v vp).N4 ≤
        Ysq K (objf y v.toMed z.toMed) + α * (diffData v z).N4 →
      L2d vp.toMed z.toMed ≤ 2 * Cs * A * L2d v.toMed z.toMed ^ (7 / 4 : ℝ) +
        (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * K ^ (-(4:ℝ))) * Mb4 r R) := by
  obtain ⟨Cs0, Cβ, hCs0, hCβ, HS⟩ := thm_sharp_H4_DF (R := R) hμ r
  obtain ⟨A0, hA0, HR⟩ := cor_rem_H4 (R := R) hμ r
  refine ⟨Cs0 + 1, Cβ, Real.sqrt A0, by linarith, hCβ, Real.sqrt_nonneg _, ?_⟩
  intro v vp z hv hvp hz y K δ α hy hK hδ hnoise hα0 hα hmin
  have hK0 : 0 < K := by linarith
  have hv1 : v.InZ μ (Qr r R) := MedH4.InZH4.toInZ v hv
  have hvp1 : vp.InZ μ (Qr r R) := MedH4.InZH4.toInZ vp hvp
  have hz1 : z.InZ μ (Qr r R) := MedH4.InZH4.toInZ z hz
  obtain ⟨β, hβ, hβ0⟩ : ∃ β : ℝ, β = Cβ * K ^ (-(4:ℝ)) ∧ 0 ≤ β :=
    ⟨_, rfl, mul_nonneg hCβ (Real.rpow_nonneg hK0.le _)⟩
  rw [← hβ] at hα ⊢
  have hMb0 : 0 ≤ Mb4 r R := Real.sqrt_nonneg _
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
      Real.sqrt A0 * L2d v.toMed z.toMed ^ (7 / 4 : ℝ) := by
    have h := HR v z hv hz K
    have eX : ∫ x in (0:ℝ)..1, (v.q x - z.q x) ^ 2 = ∫ x in Ioc (0:ℝ) 1, (z.q x - v.q x) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
    rw [L2d, eX, ← sqrt_rpow hX0, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt h
  have hYz : Yn K (objf y v.toMed z.toMed) ≤
      Real.sqrt A0 * L2d v.toMed z.toMed ^ (7 / 4 : ℝ) + Real.sqrt 2 * δ := by
    rw [ez]
    have e : Yn K (fun k => -(Rem v.toMed z.toMed k)) = Yn K (Rem v.toMed z.toMed) := by
      rw [Yn, Ysq_neg]; rfl
    have h := Yn_sub_le aRz.neg an
    rw [e] at h
    exact h.trans (add_le_add hRem (Yn_le_of_bound hδ hnoise))
  -- minimality
  have hYp : Yn K (objf y v.toMed vp.toMed) ≤
      Yn K (objf y v.toMed z.toMed) + Real.sqrt α * Mb4 r R := by
    have h1 : Ysq K (objf y v.toMed vp.toMed) ≤
        Ysq K (objf y v.toMed z.toMed) + α * Mb4 r R ^ 2 := by
      have d1 := N4_nonneg4 v vp
      have d2 := N4_le_Mb4 hv hz
      nlinarith [mul_nonneg hα0 d1, mul_le_mul_of_nonneg_left d2 hα0]
    have h2 : Ysq K (objf y v.toMed z.toMed) + α * Mb4 r R ^ 2 ≤
        (Yn K (objf y v.toMed z.toMed) + Real.sqrt α * Mb4 r R) ^ 2 := by
      have e1 := Yn_sq K (objf y v.toMed z.toMed)
      have e2 := Real.sq_sqrt hα0
      have e3 : 0 ≤ Yn K (objf y v.toMed z.toMed) * (Real.sqrt α * Mb4 r R) :=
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
  have hA1 := HS v z vp hv hz hvp K hK
  have hband : Real.sqrt (∫ k in (1:ℝ)..K, ‖DF v.q (fun x => vp.q x - z.q x) k‖ ^ 2 / k ^ 2) ≤
      Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) :=
    Real.sqrt_le_sqrt (band_le_Ysq au hK)
  have hdN : Real.sqrt ((diffData z vp).N4) ≤ Mb4 r R := by
    have := Real.sqrt_le_sqrt (N4_le_Mb4 hz hvp)
    rwa [Real.sqrt_sq hMb0] at this
  have hsα : (Cs0 + 1) * Real.sqrt α ≤ β := by
    have h1 : Real.sqrt α ≤ β / (Cs0 + 1) := by
      have := Real.sqrt_le_sqrt hα
      rwa [Real.sqrt_sq (div_nonneg hβ0 (by linarith))] at this
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hL : L2d vp.toMed z.toMed ≤ Cs0 * Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) +
      β * Mb4 r R := by
    calc L2d vp.toMed z.toMed
        ≤ Cs0 * Real.sqrt (∫ k in (1:ℝ)..K, ‖DF v.q (fun x => vp.q x - z.q x) k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(4:ℝ)) * Real.sqrt (diffData z vp).N4 := hA1
      _ ≤ _ := by
          rw [← hβ]
          exact add_le_add (mul_le_mul_of_nonneg_left hband hCs0)
            (mul_le_mul_of_nonneg_left hdN hβ0)
  have hYu0 := Yn_nonneg K (fun k => DF v.q (fun x => vp.q x - z.q x) k)
  have t1 : (Cs0 + 1) * Real.sqrt α * Mb4 r R ≤ β * Mb4 r R :=
    mul_le_mul_of_nonneg_right hsα hMb0
  have t2 : Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) ≤
      2 * (Real.sqrt A0 * L2d v.toMed z.toMed ^ (7 / 4 : ℝ) + Real.sqrt 2 * δ) +
        Real.sqrt α * Mb4 r R := by linarith
  have t3 : Cs0 * Yn K (fun k => DF v.q (fun x => vp.q x - z.q x) k) ≤
      (Cs0 + 1) * (2 * (Real.sqrt A0 * L2d v.toMed z.toMed ^ (7 / 4 : ℝ) + Real.sqrt 2 * δ) +
        Real.sqrt α * Mb4 r R) :=
    (mul_le_mul_of_nonneg_right (by linarith) hYu0).trans
      (mul_le_mul_of_nonneg_left t2 (by linarith))
  calc L2d vp.toMed z.toMed ≤ _ := hL
    _ ≤ (Cs0 + 1) * (2 * (Real.sqrt A0 * L2d v.toMed z.toMed ^ (7 / 4 : ℝ) +
          Real.sqrt 2 * δ) + Real.sqrt α * Mb4 r R) + β * Mb4 r R := add_le_add t3 le_rfl
    _ ≤ _ := by nlinarith

/-- **thm:main** (`s = 4`). -/
theorem thm_main_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ A : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ A ∧
      ∀ (Md : MedH4) (y : ℝ → ℂ) (δ ρ α₀ : ℝ) (N J₀ : ℕ) (kf α : ℕ → ℝ)
        (p q : ℕ → MedH4),
      Md.InZH4 μ r R → Measurable y → 0 ≤ δ → (∀ n, 1 ≤ kf n) →
      (∀ n, n ≤ N → ∀ k ∈ Ioc 0 (kf n), ‖y k - Fdat Md.q k‖ ≤ δ) →
      (∀ j, (p j).InZH4 μ r R) → (∀ n, (q n).InZH4 μ r R) →
      0 ≤ α₀ → α₀ ≤ (Cβ * kf 0 ^ (-(4:ℝ)) / Cs) ^ 2 →
      (∀ j, j < J₀ →
        Ysq (kf 0) (objf y (p j).toMed (p (j + 1)).toMed) + α₀ * (diffData (p j) (p (j + 1))).N4 ≤
          Ysq (kf 0) (objf y (p j).toMed Md.toMed) + α₀ * (diffData (p j) Md).N4) →
      q 0 = p J₀ →
      (∀ n, n < N → 0 ≤ α (n + 1) ∧ α (n + 1) ≤ (Cβ * kf (n + 1) ^ (-(4:ℝ)) / Cs) ^ 2 ∧
        Ysq (kf (n + 1)) (objf y (q n).toMed (q (n + 1)).toMed) +
            α (n + 1) * (diffData (q n) (q (n + 1))).N4 ≤
          Ysq (kf (n + 1)) (objf y (q n).toMed Md.toMed) + α (n + 1) * (diffData (q n) Md).N4) →
      2 * Cs * A * ρ ^ ((7 / 4 : ℝ) - 1) ≤ 1 / 4 →
      L2d (p 0).toMed Md.toMed ≤ ρ →
      2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(4:ℝ))) * Mb4 r R ≤ 3 / 4 * ρ →
      (∀ n, n < N →
        2 * Cs * A * (2 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(4:ℝ))) * Mb4 r R)) ^
            (7 / 4 : ℝ) ≤
          2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf (n + 1) ^ (-(4:ℝ))) * Mb4 r R) →
      (1 / 4 : ℝ) ^ J₀ * ρ ≤
        2 / 3 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(4:ℝ))) * Mb4 r R) →
      ∀ n, n ≤ N → L2d (q n).toMed Md.toMed ≤
        2 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(4:ℝ))) * Mb4 r R) := by
  obtain ⟨Cs, Cβ, A, hCs, hCβ, hA, HS⟩ := step_H4 (R := R) hμ r
  refine ⟨Cs, Cβ, A, hCs, hCβ, hA, ?_⟩
  intro Md y δ ρ α₀ N J₀ kf α p q hMd hy hδ hk hnoise hp hq hα0 hα0' hlev0 hq0 hlev hr he0
    hF0 hF1 hJ
  have hκ : 1 < (7 / 4 : ℝ) := by
    have : 1 / (4:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hMb0 : 0 ≤ Mb4 r R := Real.sqrt_nonneg _
  have hb : ∀ n, 0 ≤ 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(4:ℝ))) * Mb4 r R := by
    intro n
    have h1 : 0 ≤ kf n ^ (-(4:ℝ)) := Real.rpow_nonneg (by linarith [hk n]) _
    have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    positivity
  have ha : 0 ≤ 2 * Cs * A := by positivity
  have hL0 : ∀ a b : Med, 0 ≤ L2d a b := fun a b => Real.sqrt_nonneg _
  refine rlm_main (2 * Cs * A) (7 / 4 : ℝ) ρ
    (fun n => 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(4:ℝ))) * Mb4 r R) N J₀
    (fun j => if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0)
    (fun n => L2d (q n).toMed Md.toMed) ha hκ hr hb ?_ (fun n => hL0 _ _) ?_ ?_ ?_ ?_ hF0 hF1 hJ
  · intro j
    show 0 ≤ (if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0)
    split_ifs
    · exact hL0 _ _
    · exact le_rfl
  · intro j
    show (if j + 1 ≤ J₀ then L2d (p (j + 1)).toMed Md.toMed else 0) ≤
      2 * Cs * A * (if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0) ^ (7 / 4 : ℝ) +
        (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(4:ℝ))) * Mb4 r R)
    by_cases h : j + 1 ≤ J₀
    · have hj : j ≤ J₀ := by omega
      rw [if_pos h, if_pos hj]
      exact HS (p j) (p (j + 1)) Md (hp j) (hp (j + 1)) hMd y (kf 0) δ α₀ hy (hk 0) hδ
        (hnoise 0 (Nat.zero_le N)) hα0 hα0' (hlev0 j (by omega))
    · rw [if_neg h]
      have h1 : 0 ≤ (if j ≤ J₀ then L2d (p j).toMed Md.toMed else 0) ^ (7 / 4 : ℝ) := by
        apply Real.rpow_nonneg
        split_ifs
        · exact hL0 _ _
        · exact le_rfl
      have := hb 0
      have := mul_nonneg ha h1
      linarith
  · show (if 0 ≤ J₀ then L2d (p 0).toMed Md.toMed else 0) ≤ ρ
    rw [if_pos (Nat.zero_le J₀)]; exact he0
  · show L2d (q 0).toMed Md.toMed = (if J₀ ≤ J₀ then L2d (p J₀).toMed Md.toMed else 0)
    rw [if_pos le_rfl, hq0]
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := hlev n hn
    exact HS (q n) (q (n + 1)) Md (hq n) (hq (n + 1)) hMd y (kf (n + 1)) δ (α (n + 1)) hy
      (hk (n + 1)) hδ (hnoise (n + 1) (by omega)) h1 h2 h3

/-- **thm:simple** (`s = 4`). -/
theorem thm_simple_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ ρ c C kb δs CJ : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ kb ∧ 0 < δs ∧
      0 < CJ ∧
      ∀ (Md : MedH4) (y : ℝ → ℂ) (δ α₀ : ℝ) (N J₀ : ℕ) (kf α : ℕ → ℝ) (p q : ℕ → MedH4),
      Md.InZH4 μ r R → Measurable y → 0 < δ → (∀ n, 1 ≤ kf n) →
      (∀ n, n ≤ N → ∀ k ∈ Ioc 0 (kf n), ‖y k - Fdat Md.q k‖ ≤ δ) →
      (∀ j, (p j).InZH4 μ r R) → (∀ n, (q n).InZH4 μ r R) →
      0 ≤ α₀ → α₀ ≤ (Cβ * kf 0 ^ (-(4:ℝ)) / Cs) ^ 2 →
      (∀ j, j < J₀ →
        Ysq (kf 0) (objf y (p j).toMed (p (j + 1)).toMed) + α₀ * (diffData (p j) (p (j + 1))).N4 ≤
          Ysq (kf 0) (objf y (p j).toMed Md.toMed) + α₀ * (diffData (p j) Md).N4) →
      q 0 = p J₀ →
      (∀ n, n < N → 0 ≤ α (n + 1) ∧ α (n + 1) ≤ (Cβ * kf (n + 1) ^ (-(4:ℝ)) / Cs) ^ 2 ∧
        Ysq (kf (n + 1)) (objf y (q n).toMed (q (n + 1)).toMed) +
            α (n + 1) * (diffData (q n) (q (n + 1))).N4 ≤
          Ysq (kf (n + 1)) (objf y (q n).toMed Md.toMed) + α (n + 1) * (diffData (q n) Md).N4) →
      L2d (p 0).toMed Md.toMed ≤ ρ → δ ≤ δs → kb ≤ kf 0 → CJ ≤ (4:ℝ) ^ J₀ * δ →
      (∀ n, n < N → kf (n + 1) ≤ c * kf n ^ (7 / 4 : ℝ)) →
      ∀ n, n ≤ N → L2d (q n).toMed Md.toMed ≤ C * (δ + kf n ^ (-(4:ℝ))) := by
  obtain ⟨Cs, Cβ, A, hCs, hCβ, hA, HM⟩ := thm_main_H4 (R := R) hμ r
  have hs : 0 < (4:ℝ) := by linarith
  have hκ : 1 < (7 / 4 : ℝ) := by
    have : 1 / (4:ℝ) < 1 := by rw [div_lt_one hs]; linarith
    linarith
  have hκ1 : (7 / 4 : ℝ) - 1 ≠ 0 := by linarith
  have hκ1p : 0 < (7 / 4 : ℝ) - 1 := by linarith
  have ha : 0 ≤ 2 * Cs * A := by positivity
  have hMb0 : 0 ≤ Mb4 r R := Real.sqrt_nonneg _
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hγ1 : 0 < 2 * Real.sqrt 2 * Cs := by positivity
  have hγ2 : 0 ≤ 2 * Cβ * Mb4 r R := by positivity
  have hB : 0 < 4 * (2 * Cs * A) + 1 := by linarith
  obtain ⟨ρ, hρdef, hρ⟩ : ∃ ρ : ℝ, ρ = (4 * (2 * Cs * A) + 1) ^ (-(1 / ((7 / 4 : ℝ) - 1)))
      ∧ 0 < ρ := ⟨_, rfl, Real.rpow_pos_of_pos hB _⟩
  have hr : 2 * Cs * A * ρ ^ ((7 / 4 : ℝ) - 1) ≤ 1 / 4 := by
    rw [hρdef, ← Real.rpow_mul hB.le,
      show -(1 / ((7 / 4 : ℝ) - 1)) * ((7 / 4 : ℝ) - 1) = -1 by
        rw [neg_mul, one_div, inv_mul_cancel₀ hκ1],
      Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hB]
    linarith
  obtain ⟨kb, δ1, hkb, hδ1, HF0⟩ := cor_main_a hρ hγ1.le hγ2 hs
  obtain ⟨c', c, hc', hc, HF1⟩ := cor_main_b_s ha hκ hγ1.le hγ2 hs
  have hδ2 : 0 < c' ^ (1 / ((7 / 4 : ℝ) - 1)) := Real.rpow_pos_of_pos hc' _
  refine ⟨Cs, Cβ, ρ, c, 2 * (2 * Real.sqrt 2 * Cs) + 2 * (2 * Cβ * Mb4 r R) + 1, kb,
    min δ1 (c' ^ (1 / ((7 / 4 : ℝ) - 1))), 3 * ρ / (2 * (2 * Real.sqrt 2 * Cs)),
    hCs, hCβ, hρ, hc, by positivity, hkb, lt_min hδ1 hδ2, by positivity, ?_⟩
  intro Md y δ α₀ N J₀ kf α p q hMd hy hδ hk hnoise hp hq hα0 hα0' hlev0 hq0 hlev hinit hδle
    hk0 hJ0 hgrow n hn
  have hδa : δ ≤ δ1 := hδle.trans (min_le_left _ _)
  have hδb : δ ≤ c' ^ (1 / ((7 / 4 : ℝ) - 1)) := hδle.trans (min_le_right _ _)
  have hkr : ∀ m, 0 ≤ kf m ^ (-(4:ℝ)) := fun m => Real.rpow_nonneg (by linarith [hk m]) _
  have e : ∀ m, 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf m ^ (-(4:ℝ))) * Mb4 r R =
      2 * Real.sqrt 2 * Cs * δ + 2 * Cβ * Mb4 r R * kf m ^ (-(4:ℝ)) := fun m => by ring
  -- (F0)
  have hF0 : 2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(4:ℝ))) * Mb4 r R ≤ 3 / 4 * ρ := by
    rw [e 0]; exact HF0 (kf 0) δ hk0 hδ.le hδa
  -- (F1)
  have hδc : δ ^ ((7 / 4 : ℝ) - 1) ≤ c' := by
    calc δ ^ ((7 / 4 : ℝ) - 1)
        ≤ (c' ^ (1 / ((7 / 4 : ℝ) - 1))) ^ ((7 / 4 : ℝ) - 1) :=
          Real.rpow_le_rpow hδ.le hδb hκ1p.le
      _ = c' := by
          rw [← Real.rpow_mul hc'.le,
            show 1 / ((7 / 4 : ℝ) - 1) * ((7 / 4 : ℝ) - 1) = 1 by
              rw [one_div, inv_mul_cancel₀ hκ1],
            Real.rpow_one]
  have hF1 : ∀ n, n < N →
      2 * Cs * A * (2 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf n ^ (-(4:ℝ))) * Mb4 r R)) ^
          (7 / 4 : ℝ) ≤
        2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf (n + 1) ^ (-(4:ℝ))) * Mb4 r R := by
    intro m hm
    rw [e m, e (m + 1)]
    exact HF1 δ (kf m) (kf (m + 1)) hδ.le hδc (by linarith [hk m]) (by linarith [hk (m + 1)])
      (hgrow m hm)
  -- startup
  have h4 : (0:ℝ) < 4 ^ J₀ := by positivity
  have hJ : (1 / 4 : ℝ) ^ J₀ * ρ ≤
      2 / 3 * (2 * Real.sqrt 2 * Cs * δ + 2 * (Cβ * kf 0 ^ (-(4:ℝ))) * Mb4 r R) := by
    rw [one_div_pow, one_div, inv_mul_le_iff₀ h4]
    rw [div_le_iff₀ (by positivity)] at hJ0
    have t : 0 ≤ (4:ℝ) ^ J₀ * (2 * (Cβ * kf 0 ^ (-(4:ℝ))) * Mb4 r R) :=
      mul_nonneg h4.le (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCβ (hkr 0))) hMb0)
    nlinarith
  have key := HM Md y δ ρ α₀ N J₀ kf α p q hMd hy hδ.le hk hnoise hp hq hα0 hα0' hlev0 hq0
    hlev hr hinit hF0 hF1 hJ n hn
  have t1 : 0 ≤ 2 * Cβ * Mb4 r R * δ := mul_nonneg hγ2 hδ.le
  have t2 : 0 ≤ 2 * Real.sqrt 2 * Cs * kf n ^ (-(4:ℝ)) := mul_nonneg hγ1.le (hkr n)
  have t3 : 0 ≤ δ + kf n ^ (-(4:ℝ)) := add_nonneg hδ.le (hkr n)
  refine key.trans ?_
  nlinarith

/-- **cor:consistent** (`s = 4`). -/
theorem cor_consistent_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ Md M : MedH4, Md.InZH4 μ r R → M.InZH4 μ r R →
      ∀ (y : ℝ → ℂ) (K δ ηfit : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) →
      Yn K (fun k => Fdat M.q k - y k) ≤ ηfit →
      Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2) ≤
        Cs * (ηfit + Real.sqrt 2 * δ) + Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4) := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := thm_sharp_H4_diff (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun Md M hZd hZ y K δ ηfit hy hK hδ hnoise hfit => ?_⟩
  have hZ1d : Md.InZ μ (Qr r R) := MedH4.InZH4.toInZ Md hZd
  have hZ1 : M.InZ μ (Qr r R) := MedH4.InZH4.toInZ M hZ
  have h := H Md M hZd hZ K hK
  have ad : YAdm K (fun k => Fdat M.q k - Fdat Md.q k) := YAdm_Fdiff hZ1d hZ1 K
  have an : YAdm K (fun k => y k - Fdat Md.q k) :=
    YAdm.of_bound (hy.sub (measurable_Fdat Md.toMed)) hnoise
  have e : (fun k => Fdat M.q k - y k) =
      fun k => (Fdat M.q k - Fdat Md.q k) - (y k - Fdat Md.q k) := by funext k; ring
  have af : YAdm K (fun k => Fdat M.q k - y k) := by rw [e]; exact ad.sub an
  have e2 : (fun k => Fdat M.q k - Fdat Md.q k) =
      fun k => (Fdat M.q k - y k) + (y k - Fdat Md.q k) := by funext k; ring
  have htri : Yn K (fun k => Fdat M.q k - Fdat Md.q k) ≤ ηfit + Real.sqrt 2 * δ := by
    rw [e2]
    exact (Yn_add_le af an).trans (add_le_add hfit (Yn_le_of_bound hδ hnoise))
  have hband : Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M.q k - Fdat Md.q k‖ ^ 2 / k ^ 2) ≤
      ηfit + Real.sqrt 2 * δ :=
    (Real.sqrt_le_sqrt (band_le_Ysq ad hK)).trans htri
  calc Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2)
      ≤ Cs * Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M.q k - Fdat Md.q k‖ ^ 2 / k ^ 2) +
          Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4) := h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hband hCs) le_rfl

/-- **cor:consistent, minimizers** (`s = 4`). -/
theorem cor_consistent_min_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ : ℝ, 0 ≤ Cs ∧ 0 ≤ Cβ ∧ ∀ Md M : MedH4, Md.InZH4 μ r R → M.InZH4 μ r R →
      ∀ (y : ℝ → ℂ) (K δ : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) →
      (∀ M' : MedH4, M'.InZH4 μ r R →
        Yn K (fun k => Fdat M.q k - y k) ≤ Yn K (fun k => Fdat M'.q k - y k)) →
      Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2) ≤
        2 * Real.sqrt 2 * Cs * δ + Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4) := by
  obtain ⟨Cs, Cβ, hCs, hCβ, H⟩ := cor_consistent_H4 (R := R) hμ r
  refine ⟨Cs, Cβ, hCs, hCβ, fun Md M hZd hZ y K δ hy hK hδ hnoise hmin => ?_⟩
  have h1 : Yn K (fun k => Fdat Md.q k - y k) ≤ Real.sqrt 2 * δ :=
    Yn_le_of_bound hδ fun k hk => by rw [norm_sub_rev]; exact hnoise k hk
  have h := H Md M hZd hZ y K δ (Real.sqrt 2 * δ) hy hK hδ hnoise ((hmin Md hZd).trans h1)
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **prop:stat** (`s = 4`), with the variational inequality as hypothesis. -/
theorem prop_stat_H4 {μ R : ℝ} (hμ : 0 < μ) (r : Ref4) :
    ∃ Cs Cβ CR : ℝ, 0 < Cs ∧ 0 ≤ Cβ ∧ 0 ≤ CR ∧ ∀ Md M : MedH4, Md.InZH4 μ r R →
      M.InZH4 μ r R → ∀ (y : ℝ → ℂ) (K δ : ℝ), Measurable y → 1 ≤ K → 0 ≤ δ →
      (∀ k ∈ Ioc 0 K, ‖y k - Fdat Md.q k‖ ≤ δ) →
      0 ≤ Yip K (fun k => Fdat M.q k - y k) (fun k => DF M.q (hd M.toMed Md.toMed) k) →
      2 * CR * Cs * Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) ≤ 1 →
      L2d M.toMed Md.toMed ≤ 4 * Real.sqrt 2 * Cs * δ +
        5 / 2 * (Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4)) := by
  obtain ⟨Cs0, Cβ, hCs0, hCβ, HS⟩ := thm_sharp_H4_diff (R := R) hμ r
  refine ⟨Cs0 + 1, Cβ, Real.sqrt (cRem μ (Qr r R)), by linarith, hCβ, Real.sqrt_nonneg _, ?_⟩
  intro Md M hZd hZ y K δ hy hK hδ hnoise hVI hH1
  have hK0 : 0 < K := by linarith
  have hd1 : Md.InZ μ (Qr r R) := MedH4.InZH4.toInZ Md hZd
  have hv1 : M.InZ μ (Qr r R) := MedH4.InZH4.toInZ M hZ
  have hC : 0 ≤ cRem μ (Qr r R) := by
    obtain ⟨hP, hE, hα, hCu, hCm, hCr, hH1', hNn⟩ := consts_nonneg hv1 hd1
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
    have hc0 : 0 < c0 μ (Qr r R) := lt_min hμ (by positivity)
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
  have h2 : Yn K (Rem M.toMed Md.toMed) ≤ Real.sqrt (cRem μ (Qr r R)) *
      Real.sqrt ((∫ x in Ioc (0:ℝ) 1, (Md.q x - M.q x) ^ 2) +
        ∫ x in Ioc (0:ℝ) 1, (Md.q1 x - M.q1 x) ^ 2) * L2d M.toMed Md.toMed := by
    rw [eX, mul_assoc, ← Real.sqrt_mul (add_nonneg hX0 hD0), ← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hrem
  -- thm:sharp (two-point)
  have h3 : L2d M.toMed Md.toMed ≤ (Cs0 + 1) * Yn K (fun k => Fdat M.q k - Fdat Md.q k) +
      Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4) := by
    have h := HS Md M hZd hZ K hK
    have hb : Real.sqrt (∫ k in (1:ℝ)..K, ‖Fdat M.q k - Fdat Md.q k‖ ^ 2 / k ^ 2) ≤
        Yn K (fun k => Fdat M.q k - Fdat Md.q k) := Real.sqrt_le_sqrt (band_le_Ysq ae hK)
    have t := mul_le_mul_of_nonneg_left hb hCs0
    show Real.sqrt (∫ x in (0:ℝ)..1, (M.q x - Md.q x) ^ 2) ≤ _
    nlinarith
  have hB0 : 0 ≤ Cβ * K ^ (-(4:ℝ)) * Real.sqrt ((diffData Md M).N4) :=
    mul_nonneg (mul_nonneg hCβ (Real.rpow_nonneg hK0.le _)) (Real.sqrt_nonneg _)
  have hfin := stat_arith hE0 (mul_nonneg (Real.sqrt_nonneg 2) hδ) hB0
    (by linarith : (0:ℝ) < Cs0 + 1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h1 h2 h3 hH1
  calc L2d M.toMed Md.toMed ≤ _ := hfin
    _ = _ := by ring

end PaperVerify.IM2

#print axioms PaperVerify.IM2.step_H4
#print axioms PaperVerify.IM2.thm_main_H4
#print axioms PaperVerify.IM2.thm_simple_H4
#print axioms PaperVerify.IM2.cor_consistent_H4
#print axioms PaperVerify.IM2.cor_consistent_min_H4
#print axioms PaperVerify.IM2.prop_stat_H4
