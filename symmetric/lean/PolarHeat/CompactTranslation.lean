/-
Differentiate a compact locally Lipschitz translate with an almost everywhere derivative.
-/
import PolarHeat.ConeDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

lemma ae_free (h : CentralForm R L) (q : V) :
    ∀ᵐ x ∂(volume : Measure V), Free R q x := by
  have he (i : ι) : ∀ᵐ x ∂(volume : Measure V), ⟪(R i).a,x⟫ ≠ 0 := by
    let S := LinearMap.ker (innerSL ℝ (R i).a).toLinearMap
    have hs : S ≠ ⊤ := by
      intro ht
      have hn : (R i).a ∈ S := ht.symm ▸ Submodule.mem_top
      exact (real_inner_self_pos.mpr (h.nonzero i)).ne' hn
    exact ae_iff.mpr (by
      simp only [not_not]
      exact Measure.addHaar_submodule volume S hs)
  filter_upwards [ae_all_iff.mpr he] with x hx i _
  exact hx i

omit [MeasurableSpace V] [BorelSpace V] in
lemma lip_bound (hf : LocallyLipschitz f) (hs : HasCompactSupport f) (v : V) :
    ∃ (S : Set V) (M : ℝ), IsCompact S ∧ ∀ x,
      LipschitzOnWith (Real.nnabs (S.indicator (fun _ => M) x))
        (fun t : ℝ => f (x+t • v)) (closedBall 0 1) := by
  obtain ⟨r,hr⟩ := hs.isCompact.isBounded.subset_closedBall (0:V)
  let S := closedBall (0:V) (r + ‖v‖)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:V) (r + ‖v‖ + ‖v‖)) hf.locallyLipschitzOn
  refine ⟨S,K*‖v‖,isCompact_closedBall _ _,fun x => ?_⟩
  have hp {t : ℝ} (ht : t ∈ closedBall (0:ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    rw [mem_closedBall,dist_zero_right] at ht
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  by_cases hx : x ∈ S
  · have hin (t : ℝ) (ht : t ∈ closedBall (0:ℝ) 1) :
        x+t • v ∈ closedBall (0:V) (r+‖v‖+‖v‖) := by
      rw [mem_closedBall,dist_zero_right]
      exact (norm_add_le ..).trans (add_le_add (by simpa [S] using hx) (hp ht))
    rw [Set.indicator_of_mem hx]
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    refine (hK.dist_le_mul _ (hin t ht) _ (hin u hu)).trans ?_
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm,Real.coe_nnabs,
      abs_of_nonneg (by positivity)]
    exact (by rw [mul_comm ‖t-u‖,mul_assoc])
  have he (t : ℝ) (ht : t ∈ closedBall (0:ℝ) 1) : f (x+t • v) = 0 := by
    by_contra hn
    have hh := hr (subset_tsupport f hn)
    rw [mem_closedBall,dist_zero_right] at hh
    apply hx
    rw [mem_closedBall,dist_zero_right,← add_sub_cancel_right x (t • v)]
    exact (norm_sub_le ..).trans (add_le_add hh (hp ht))
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  rw [he t ht,he u hu,dist_self]
  positivity

theorem lip_integral (hf : LocallyLipschitz f) (hs : HasCompactSupport f) (v : V)
    (hd : ∀ᵐ x ∂(volume : Measure V),
      HasDerivAt (fun t : ℝ => f (x+t • v)) (g x) 0) :
    Integrable g ∧ (∫ x, g x) = 0 := by
  obtain ⟨S,M,hS,hM⟩ := lip_bound hf hs v
  have hc := hf.continuous
  have hg : AEStronglyMeasurable g volume := by
    have he : Measurable (fun x => deriv (fun t : ℝ => f (x+t • v)) 0) :=
      (measurable_deriv_with_param (f := fun (x : V) (t : ℝ) => f (x+t • v))
        (hc.comp (by fun_prop))).comp (measurable_id.prodMk measurable_const)
    exact he.aestronglyMeasurable.congr (hd.mono fun _ h => h.deriv)
  obtain ⟨hi,ht⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun (t : ℝ) x => f (x+t • v)) (bound := S.indicator fun _ => M)
    (closedBall_mem_nhds (0:ℝ) zero_lt_one)
    (Eventually.of_forall fun t => (hc.comp (by fun_prop)).aestronglyMeasurable)
    (by simpa using hc.integrable_of_hasCompactSupport hs (μ := volume))
    hg (Eventually.of_forall hM)
    ((integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet) hd
  simp only [integral_add_right_eq_self] at ht
  exact ⟨hi,ht.unique (hasDerivAt_const _ _)⟩
end
end PolarHeat.Stratum
