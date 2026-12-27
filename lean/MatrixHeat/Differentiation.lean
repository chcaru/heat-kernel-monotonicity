/-
Differentiate a time-dependent Haar integral using compactness.
The time neighborhood can be any compact interval about the point.
-/
import MatrixHeat.Haar

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem haar_deriv (hn : 0 < n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → SU n → E} {a b : ℝ} (ha : a < t) (hb : t < b)
    (hf : ∀ r ∈ Set.Icc a b, Continuous (f r))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.univ))
    (hd : ∀ r ∈ Set.Icc a b, ∀ x, HasDerivAt (fun s => f s x) (g r x) r) :
    HasDerivAt (fun s => ∫ x, f s x ∂haar hn) (∫ x, g t x ∂haar hn) t := by
  letI := su_compact hn
  have ht : t ∈ Set.Icc a b := ⟨ha.le,hb.le⟩
  have hc : Continuous (g t) := hg.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht,Set.mem_univ x⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hg
  have hnb := Icc_mem_nhds ha hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haar hn) (F := f) (F' := g) (bound := fun _ => C) hnb ?_
    (haar_integrable hn (hf t ht)) hc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hnb] with r hr
    exact (hf r hr).aestronglyMeasurable
  · exact Eventually.of_forall fun x r hr => hC (r,x) ⟨hr,trivial⟩
  · exact Eventually.of_forall fun x r hr => hd r hr x

variable {F H : Mat n → ℂ} {X : Mat n}

def Along (X : Mat n) (F H : Mat n → ℂ) : Prop :=
  ∀ M t, HasDerivAt (fun s => F (trajectory M X s)) (H (trajectory M X t)) t

theorem Along.mean_zero (hn : 0 < n) (hx : Tangent X) (h : Along X F H)
    (hf : Continuous F) (hh : Continuous H) : (∫ g : SU n, H g.val ∂haar hn) = 0 := by
  let A := fun (r : ℝ) (g : SU n) => trajectory g.val X r
  have hv : Continuous (fun r : ℝ => NormedSpace.exp (r • X)) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_exp_smul_const X r).continuousAt
  have hc : Continuous (Function.uncurry A) :=
    (continuous_subtype_val.comp continuous_snd).mul
      (hv.comp continuous_fst)
  have he (s : ℝ) : (∫ g, F (A s g) ∂haar hn) = ∫ g : SU n, F g.val ∂haar hn :=
    integral_mul_right_eq_self (μ := haar hn) (fun g => F g.val) (ray X hx.path s)
  have hd := haar_deriv hn (f := fun s g => F (A s g)) (g := fun s g => H (A s g))
    (show (-1:ℝ) < 0 by norm_num) zero_lt_one
    (fun _ _ => hf.comp (hc.comp (continuous_const.prodMk continuous_id)))
    (hh.comp hc).continuousOn (fun r _ g => h g.val r)
  simp only [he,A,trajectory_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end HeatKernel.FirstFoot.MatrixHeat
