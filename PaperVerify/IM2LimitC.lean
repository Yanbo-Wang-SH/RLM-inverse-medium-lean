import PaperVerify.IM2LimitB

/-! # compactness of the class `Z` (`s = 3 + σ`), part C

The limit stays in the ball: the `L²` parts converge, the Slobodeckij part is lower
semicontinuous (`Sem_lsc`). -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperVerify.IM2

open PaperVerify.RLM
open PaperVerify.InterpFrac (Sem)

lemma int_sq_eta {w wn : ℝ → ℝ} {ε η : ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hwn : ContinuousOn wn (Icc 0 1)) (hε : ∀ x ∈ Icc (0:ℝ) 1, |w x - wn x| ≤ ε) (hη : 0 < η) :
    ∫ x in (0:ℝ)..1, w x ^ 2 ≤ (1 + η) * (∫ x in (0:ℝ)..1, wn x ^ 2) + (1 + 1 / η) * ε ^ 2 := by
  have i1 : IntervalIntegrable (fun x => w x ^ 2) volume 0 1 :=
    (hw.pow 2).intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable (fun x => (1 + η) * wn x ^ 2 + (1 + 1 / η) * ε ^ 2) volume 0 1 :=
    ((continuousOn_const.mul (hwn.pow 2)).add continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have h := intervalIntegral.integral_mono_on zero_le_one i1 i2 fun x hx => by
    show w x ^ 2 ≤ (1 + η) * wn x ^ 2 + (1 + 1 / η) * ε ^ 2
    have hb : (w x - wn x) ^ 2 ≤ ε ^ 2 := by
      have := abs_le.1 (hε x hx)
      exact sq_le_sq' this.1 this.2
    have key : (1 + η) * wn x ^ 2 + (1 + 1 / η) * (w x - wn x) ^ 2 - w x ^ 2 =
        (η * wn x - (w x - wn x)) ^ 2 / η := by field_simp; ring
    have hpos : 0 ≤ (η * wn x - (w x - wn x)) ^ 2 / η := by positivity
    have : (1 + 1 / η) * (w x - wn x) ^ 2 ≤ (1 + 1 / η) * ε ^ 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    linarith
  have e : ∫ x in (0:ℝ)..1, ((1 + η) * wn x ^ 2 + (1 + 1 / η) * ε ^ 2) =
      (1 + η) * (∫ x in (0:ℝ)..1, wn x ^ 2) + (1 + 1 / η) * ε ^ 2 := by
    have j1 : IntervalIntegrable (fun x => (1 + η) * wn x ^ 2) volume 0 1 :=
      (continuousOn_const.mul (hwn.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have j2 : IntervalIntegrable (fun _ : ℝ => (1 + 1 / η) * ε ^ 2) volume 0 1 :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  rw [e] at h
  exact h

lemma eta_eps_le {D R2 : ℝ} (hR : 0 ≤ R2)
    (h : ∀ η > 0, ∀ ε > 0, D ≤ (1 + η) * R2 + 4 * (1 + 1 / η) * ε ^ 2 + ε) : D ≤ R2 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = δ / (2 * (R2 + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 4 * (1 + 1 / η) + 1 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcd]; positivity
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = min 1 (δ / (2 * c)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεd]; exact min_le_left _ _
  have hε2 : c * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * c) := by rw [hεd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη2 : η * R2 ≤ δ / 2 := by
    have h1 : η * (R2 + 1) = δ / 2 := by rw [hηd]; field_simp
    nlinarith
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have h3 := h η hη ε hε
  have h4 : 4 * (1 + 1 / η) * ε ^ 2 + ε ≤ c * ε := by
    have : 4 * (1 + 1 / η) * ε ^ 2 ≤ 4 * (1 + 1 / η) * ε :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [hcd]; linarith
  linarith

end PaperVerify.IM2
