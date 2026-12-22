import PaperVerify.RLMForward2

/-! # Joint measurability of the Jost solution and the impedance in `(k, x)`

Infrastructure: the Neumann terms of a Volterra equation with a parameter are jointly continuous,
the solution is jointly measurable; hence `(k,x) ↦ φ₊(x,k)`, `φ₊'`, `p` are measurable on `ℝ²`.
(Needed for Fubini/Tonelli in the `Y_n` estimates of the paper, thm:rem.) -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.Volterra

variable {K : ℝ → ℝ → ℝ → ℂ} {f : ℝ → ℝ → ℂ} {b : ℝ}

lemma continuous_delta_param (hK : Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ∀ n, Continuous (fun p : ℝ × ℝ => delta (K p.1) b (f p.1) n p.2)
  | 0 => hf
  | n + 1 => by
    have ih := continuous_delta_param hK hf n
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun (p : ℝ × ℝ) t => K p.1 p.2 t * delta (K p.1) b (f p.1) n t)
      (a₀ := b) (s := fun p : ℝ × ℝ => p.2) ?_ continuous_snd
    · have e : (fun p : ℝ × ℝ => delta (K p.1) b (f p.1) (n + 1) p.2) =
          fun p => -∫ t in b..p.2, K p.1 p.2 t * delta (K p.1) b (f p.1) n t := by
        funext p; simp only [delta, Vop]; rw [integral_symm]
      rw [e]; exact h.neg
    · exact (hK.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))).mul
        (ih.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)))

lemma measurable_sol_param (hK : Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hsum : ∀ p : ℝ × ℝ, Summable fun n => delta (K p.1) b (f p.1) n p.2) :
    Measurable (fun p : ℝ × ℝ => sol (K p.1) b (f p.1) p.2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N (p : ℝ × ℝ) => ∑ n ∈ Finset.range N, delta (K p.1) b (f p.1) n p.2)
    (fun N => ?_) ?_
  · exact Finset.measurable_sum _ fun n _ => (continuous_delta_param hK hf n).measurable
  · rw [tendsto_pi_nhds]; intro p; exact (hsum p).hasSum.tendsto_sum_nat

end PaperVerify.Volterra

namespace PaperVerify.RLM

lemma measurable_param_integral_k {F : ℝ → ℝ → ℂ} (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2)) (x : ℝ) :
    Measurable (fun k => ∫ t in x..1, F k t) := by
  have hs : StronglyMeasurable (fun p : ℝ × ℝ => F p.1 p.2) := hF.stronglyMeasurable
  have h1 : StronglyMeasurable (fun k => ∫ t, F k t ∂(volume.restrict (Ioc x 1))) :=
    hs.integral_prod_right' (ν := volume.restrict (Ioc x 1))
  have h2 : StronglyMeasurable (fun k => ∫ t, F k t ∂(volume.restrict (Ioc 1 x))) :=
    hs.integral_prod_right' (ν := volume.restrict (Ioc 1 x))
  exact h1.measurable.sub h2.measurable
lemma continuous_param_integral_x {F : ℝ → ℝ → ℂ} (hFc : ∀ k, Continuous (F k)) (k : ℝ) :
    Continuous (fun x => ∫ t in x..1, F k t) := by
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun (_ : ℝ) t => F k t) (a₀ := 1) (s := id)
      ((hFc k).comp continuous_snd) continuous_id
  have e : (fun x => ∫ t in x..1, F k t) = fun x => -∫ t in (1:ℝ)..id x, F k t := by
    funext x; rw [integral_symm]; rfl
  rw [e]; exact this.neg
lemma measurable_param_integral_of {F : ℝ → ℝ → ℂ} (hm : ∀ x : ℝ, Measurable (fun k => ∫ t in x..1, F k t))
    (hc : ∀ k, Continuous (fun x => ∫ t in x..1, F k t)) :
    Measurable (fun p : ℝ × ℝ => ∫ t in p.2..1, F p.1 t) := by
  have h : Measurable (Function.uncurry fun (x k : ℝ) => ∫ t in x..1, F k t) :=
    measurable_uncurry_of_continuous_of_measurable (fun k => hc k) hm
  have e : (fun p : ℝ × ℝ => ∫ t in p.2..1, F p.1 t) =
      (Function.uncurry fun (x k : ℝ) => ∫ t in x..1, F k t) ∘ Prod.swap := by
    funext p; rfl
  rw [e]; exact h.comp measurable_swap

/-- a parametric interval integral `∫_x^1 F(k,t) dt` of a jointly measurable, `t`-continuous
integrand is jointly measurable -/
lemma measurable_param_integral {F : ℝ → ℝ → ℂ} (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (hFc : ∀ k, Continuous (F k)) :
    Measurable (fun p : ℝ × ℝ => ∫ t in p.2..1, F p.1 t) :=
  measurable_param_integral_of (measurable_param_integral_k hF) (continuous_param_integral_x hFc)

variable {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0)
include hq hq0

lemma measurable_jost : Measurable (fun p : ℝ × ℝ => jost q p.1 p.2) := by
  refine PaperVerify.Volterra.measurable_sol_param (K := jK q) (f := fun k x => cexp (I * k * x))
    ?_ (by fun_prop) fun p => ?_
  · unfold jK
    fun_prop
  · obtain ⟨κ, hκ, hKb, hK0, hK⟩ := jK_props (k := p.1) hq hq0
    exact PaperVerify.Volterra.summable_delta hκ hKb hK0 hK (by fun_prop) (M := 1)
      (fun x => by rw [show I * (p.1:ℂ) * (x:ℂ) = ((p.1 * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]) p.2

lemma measurable_jS : Measurable (fun p : ℝ × ℝ => jS q p.1 p.2) := by
  have hj := measurable_jost hq hq0
  refine measurable_param_integral (F := fun k t => (Real.sin (k * t) : ℂ) * ((q t : ℂ) * jost q k t))
    ?_ fun k => ?_
  · exact (Complex.measurable_ofReal.comp (Real.measurable_sin.comp (measurable_fst.mul measurable_snd))).mul
      ((Complex.measurable_ofReal.comp (hq.measurable.comp measurable_snd)).mul hj)
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      ((Complex.continuous_ofReal.comp hq).mul (continuous_jost hq hq0))

lemma measurable_jC : Measurable (fun p : ℝ × ℝ => jC q p.1 p.2) := by
  have hj := measurable_jost hq hq0
  refine measurable_param_integral (F := fun k t => (Real.cos (k * t) : ℂ) * ((q t : ℂ) * jost q k t))
    ?_ fun k => ?_
  · exact (Complex.measurable_ofReal.comp (Real.measurable_cos.comp (measurable_fst.mul measurable_snd))).mul
      ((Complex.measurable_ofReal.comp (hq.measurable.comp measurable_snd)).mul hj)
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      ((Complex.continuous_ofReal.comp hq).mul (continuous_jost hq hq0))

lemma measurable_jost' : Measurable (fun p : ℝ × ℝ => jost' q p.1 p.2) := by
  have h1 := measurable_jS hq hq0
  have h2 := measurable_jC hq hq0
  unfold jost'
  have hk : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.measurable_ofReal.comp measurable_fst
  have hx : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ)) := Complex.measurable_ofReal.comp measurable_snd
  refine ((measurable_const.mul hk).mul (Complex.measurable_exp.comp ((measurable_const.mul hk).mul hx))).add
    ((hk.pow_const 2).mul (((Complex.measurable_ofReal.comp
      (Real.measurable_sin.comp (measurable_fst.mul measurable_snd))).mul h1).add
      ((Complex.measurable_ofReal.comp
      (Real.measurable_cos.comp (measurable_fst.mul measurable_snd))).mul h2)))

lemma measurable_imp : Measurable (fun p : ℝ × ℝ => imp q p.1 p.2) := by
  unfold imp
  exact (measurable_jost' hq hq0).div ((measurable_const.mul
    (Complex.measurable_ofReal.comp measurable_fst)).mul (measurable_jost hq hq0))

end PaperVerify.RLM
