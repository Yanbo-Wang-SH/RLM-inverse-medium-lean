# RLM-inverse-medium-lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25528664.svg)](https://doi.org/10.5281/zenodo.25528664)

Lean 4 + Mathlib formalization accompanying the paper

> **Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem**
> Yanbo Wang, Dan Liao

The theorems, propositions and corollaries of the paper are proved here from the differential
equation `φ'' + k²(1+q)φ = 0`, with no `sorry` and no axioms other than the standard ones of Lean
and Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The auxiliary lemmas are proved in the
form used by these theorems; the differences from the text are listed below. The remarks and the
numerical experiments are not formalized.

## The admissible class

The whole range `s > 7/2` is covered by three families of classes. The last letters of the theorem
names say which one is meant.

| Suffix | Range of `s` | Class `Z` | File |
|---|---|---|---|
| `_Hs` | `s = 3 + σ`, `1/2 < σ < 1` | `MedHs`, `InZHs` | `RLMHs.lean` |
| `_W` | integers `s = p + 4`, `p = 0, 1, 2, …` | `MedW`, `InZW` | `IM2ClassW.lean` |
| `_V` | `s = p + 4 + σ`, `0 < σ < 1` | `MedV`, `InZV` | `IM2ClassV.lean` |

Each class is the ball `‖q − q_ref‖_{H^s} ≤ R` with `1 + q ≥ μ` and `q = q' = 0` at both endpoints.
The `H^s` norm is the sum of the `L²` norms of the derivatives and, for non-integer `s`, the
Sobolev–Slobodeckij seminorm of the highest one. In the `_W` and `_V` classes the highest
derivative is a weak derivative in `L²`. Theorems without a suffix are proved on the larger class `Med.InZ μ Q` of
`C³` media with `|q|, |q'|, |q''|, |q⁽³⁾| ≤ Q`, which contains the three classes above
(`InZHs.toInZ`, `InZW.toInZ`, `InZV.toInZ`).

The suffixes `_H4`, `_G`, `_I` belong to earlier versions of the classes, with a pointwise or
continuous highest derivative. The table below does not use them.

## Statements of the paper and Lean theorems

All names are in the namespace `PaperVerify`; files are in the directory `PaperVerify/`.

| Paper | Label | Lean theorems | Files |
|---|---|---|---|
| Lemma 3.1 | `lem:step` | `RLM.step`, `IM2.step_Hs`, `IM2.step_W`, `IM2.step_V` | `RLMStep.lean`, `IM2Step.lean`, `IM2PipeW.lean`, `IM2PipeV.lean` |
| Lemma 3.2 | `lem:same` | `RLM.same`, `RLM.same_explicit` | `RLMConvergence.lean` |
| Lemma 4.1 | `lem:basic` | `RLM.lem_basic`, `RLM.Med.imp_re`, `RLM.Med.imp_re_ge`, `RLM.norm_Ef_le` | `RLMForward.lean`, `RLMImpBounds.lean`, `RLMForward2.lean` |
| Lemma 4.2 | `lem:jost` (note 4) | `IM2.mfun_sub_one_le`, `RLM.Med.InZ.mfun_le`, `RLM.Med.InZ.m1_le'`, `RLM.Med.InZ.m2_le'` | `IM2TwoMed.lean`, `RLMUniform.lean` |
| Lemma 4.3 | `lem:H` | `RLM.Med.imp_sub_nu_le`, `RLM.imp_deriv_le`, `IM2.d2imp_le` | `RLMImpBounds.lean`, `RLMRemThm.lean`, `IM2Pw1.lean` |
| Lemma 4.5 | `lem:Rexact` | `RLM.Rexact_a`, `RLM.hasDerivAt_udiff`, `RLM.udiff_repr`, `RLM.norm_udiff_le`, `RLM.rexact` | `RLMIdent.lean`, `RLMForward2.lean` |
| Lemma 4.6 | `lem:lin` | `RLM.norm_rem_le` | `RLMForward2.lean` |
| Theorem 5.1 | `thm:ls` | `RLM.Med.thm_ls_unif`, `RLM.thm_ls_Hs` | `RLMUniform.lean`, `RLMHs.lean` |
| Lemma 5.2 | `lem:sq` | `TransOp.cor_sq`, `TransOp.abs_L_le`, `TransOp.measurable_Lsq` | `RLMTOSq.lean`, `RLMFourier.lean` |
| Lemma 5.3 | `lem:fourier` | `TransOp.lem_fourier`, `RLM.Med.DF_eq_Jk`, `RLM.volterra_inverse_bound_L2` | `RLMFourier.lean`, `RLMLsPhys.lean`, `RLMVolterraL2.lean` |
| Lemma 5.4 | `lem:conc` (note 4) | `ConcUnique.conc_plancherel`, `ConcLambda.lambda0_lt_one` | `ConcPlancherel.lean`, `ConcLambda.lean` |
| Lemma 5.5 | `lem:tail` | `RLM.Med.InZ.DF_tail_unif` | `RLMUniform.lean` |
| Theorem 5.8 | `thm:global` | `IM2.thm_global` | `IM2Global.lean` |
| Lemma 6.1 | `lem:planch` | `RLM.Med.planch_phys` | `RLMPlanchPhys.lean` |
| Lemma 6.2 | `lem:ident` | `RLM.ident_phys` | `RLMRemThm.lean` |
| Theorem 6.3 | `thm:rem` | `RLM.thm_rem` | `RLMRemMain.lean` |
| Corollary 6.4 | `cor:rem` | `RLM.cor_rem_Hs`, `IM2.cor_rem_W`, `IM2.cor_rem_V` | `RLMHs.lean`, `IM2SharpW.lean`, `IM2SharpV.lean` |
| Proposition 6.5 | `prop:pw` | `IM2.prop_pw` | `IM2Pw.lean` |
| Theorem 7.1 | `thm:simple` | `IM2.thm_simple_Hs`, `IM2.thm_simple_W`, `IM2.thm_simple_V` | `IM2Simple.lean`, `IM2PipeW.lean`, `IM2PipeV.lean` |
| Theorem 7.1, number of levels | `thm:simple` | `IM2.levels_rule` | `IM2LevelsRule.lean` |
| Theorem 7.2 | `thm:main` | `IM2.thm_main_Hs`, `IM2.thm_main_W`, `IM2.thm_main_V` | `IM2Main.lean`, `IM2PipeW.lean`, `IM2PipeV.lean` |
| Corollary 7.3 | `cor:main` | `IM2.cor_main_a`, `IM2.cor_main_b_s`, `RLM.cor_main_c` | `IM2CorMain.lean`, `RLMStep.lean` |
| Corollary 7.5 | `cor:consistent` | `IM2.cor_consistent_Hs`, `IM2.cor_consistent_W`, `IM2.cor_consistent_V` | `IM2Consistent.lean`, `IM2PipeW.lean`, `IM2PipeV.lean` |
| Corollary 7.5, minimizers | `cor:consistent` | `IM2.cor_consistent_min_Hs`, `IM2.cor_consistent_min_W`, `IM2.cor_consistent_min_V` | `IM2Consistent.lean`, `IM2PipeW.lean`, `IM2PipeV.lean` |
| Corollary 7.5, existence of minimizers | `cor:consistent` | `IM2.exists_minimizer_Hs`, `IM2.exists_minimizer_W`, `IM2.exists_minimizer_V` | `IM2Minimizer.lean`, `IM2MinimizerW.lean`, `IM2MinimizerV.lean` |
| Proposition 7.6 | `prop:stat` | `IM2.prop_stat_fixed_Hs`, `IM2.prop_stat_fixed_W`, `IM2.prop_stat_fixed_V` | `IM2StatVI.lean`, `IM2ConvexW.lean`, `IM2ConvexV.lean` |
| Theorem 7.7, derivative | `thm:sharp` | `IM2.thm_sharp_Hs_DF`, `IM2.thm_sharp_W_dir`, `IM2.thm_sharp_V_dir` | `IM2SharpHs.lean`, `IM2SharpDir.lean` |
| Theorem 7.7, difference | `thm:sharp` | `IM2.thm_sharp_Hs_diff`, `IM2.thm_sharp_W_diff`, `IM2.thm_sharp_V_diff` | `IM2SharpHs.lean`, `IM2SharpW.lean`, `IM2SharpV.lean` |
| Theorem 7.8, difference | `thm:bandlower` | `IM2.thm_bandlower_Hs`, `IM2.thm_bandlower_W`, `IM2.thm_bandlower_V` | `IM2BandLowerHs.lean`, `IM2BandLowerW.lean`, `IM2EmbedV.lean` |
| Theorem 7.8, derivative | `thm:bandlower` | `IM2.thm_bandlower_Hs_DF`, `IM2.thm_bandlower_W_DF`, `IM2.thm_bandlower_V_DF` | `IM2BandLowerHs.lean`, `IM2BandLowerW.lean`, `IM2EmbedV.lean` |
| Theorem 7.9 | `thm:remlower` | `IM2.thm_remlower_Hs`, `IM2.thm_remlower_W`, `IM2.thm_remlower_V` | `IM2RemLowerHs.lean`, `IM2RemLowerW.lean`, `IM2EmbedV.lean` |
| Proposition A.1 | `prop:to` (note 4) | `TransOp.psi_K`, `TransOp.Bfun_eq`, `TransOp.Bfun_eq_zero`, `TransOp.abs_Kker_le` | `RLMTOKform.lean`, `RLMTOSum.lean`, `RLMTOSq.lean` |
| Corollary A.2 | `cor:sq` | `TransOp.cor_sq`, `TransOp.abs_L_le` | `RLMTOSq.lean` |

Main definitions: `RLM.jost` (the solution `φ₊`), `RLM.imp` (the impedance `p`), `RLM.Fdat` (the data
`F(q)`), `RLM.DF` (the linearization), `RLM.Rem` (the remainder `R`), `RLM.omg` (the weight `ω`),
`IM2.Yn` (the norm of `Y_K`) and `IM2.L2d` (the `L²(0,1)` distance).

## Differences from the text

1. **Data norm.** In thm:ls, thm:global and thm:sharp the data term is the integral over `[1,K]` with
   weight `k⁻²`. It is at most the `Y_K` norm, so the Lean statements imply those of the paper.
2. **Algorithm.** An update enters thm:main and thm:simple only through the inequality "the
   objective at the new iterate is at most its value at the true medium", which every minimizer
   satisfies. The diameter `M` of `Z` is replaced by an upper bound that depends only on `q_ref` and `R`
   (`Mb`, `MbW`, `MbV`). The condition on `J₀` in thm:simple is written `C_J ≤ 4^{J₀} δ`.
3. **Sharpness.** thm:bandlower and thm:remlower are proved for `Z` equal to a ball of any radius `R > 0`
   centered at `q_ref = 0`, with `0 < μ < 1`.
4. **Auxiliary lemmas.** Three of them are proved only in the form used in the proofs:
   * lem:jost: the bounds for `m − 1`, for `∂_τ m` (as `|∂_τ m| ≤ C`) and for `∂_τ² m`. The bound for
     `∂_τ³ m` and the lower bound `|m| ≥ 1/2` are not stated.
   * lem:conc: the monotonicity of `λ₀(T)` in `T` is not stated.
   * prop:to: the kernel is constructed as a measurable function with a uniform bound
     `|K| ≤ ½ A T e^{A T²}`, where `A` bounds `|V|`. Its continuity and the bound by `Σ₀`, `Σ₁` are not stated.
5. **thm:global** is derived from the estimate behind thm:sharp and an elementary interpolation, not by
   the two integrations by parts of the text. The statement is the same.

## Building and checking

Requirements: Linux or macOS and an internet connection (Mathlib and its precompiled cache, about 5 GB).

```bash
bash setup_and_build.sh        # installs elan if needed, fetches the Mathlib cache, runs `lake build`
lake env lean Axioms.lean      # prints the axioms used by the theorems in the table
```

* Lean `v4.37.0-rc2` (file `lean-toolchain`), Mathlib commit
  `8b238bd1bd610faa53265b8205effbfe1c7662e2` (pinned in `lake-manifest.json`). Do not run `lake update`.
* A successful build reports no error and no `declaration uses 'sorry'`. `Axioms.lean` must print
  `[propext, Classical.choice, Quot.sound]`, or a subset of it, for each theorem.

## Layout

* `PaperVerify.lean`: root file.
* `PaperVerify/`: all sources needed (161 files, 35164 lines). The files `IM2*.lean` contain the results on the
  Sobolev classes; `RLM*.lean`, `Planch*.lean`, `Conc*.lean` and `Interp*.lean` contain the
  forward problem, the transformation operators, the Plancherel and concentration estimates and
  the interpolation inequalities. The remaining files are general lemmas.
* `Axioms.lean`: `#print axioms` for the 83 theorems in the table.

Some comments in the sources are in Chinese.

## Citation

If you use this code, please cite the paper (see `CITATION.cff`, or the "Cite this repository"
button on GitHub). Archived on Zenodo: DOI [10.5281/zenodo.25528664](https://doi.org/10.5281/zenodo.25528664) (all versions; v1.0.0: [10.5281/zenodo.25528665](https://doi.org/10.5281/zenodo.25528665)).

## License

Apache License 2.0 (the same as Mathlib). See `LICENSE`.
