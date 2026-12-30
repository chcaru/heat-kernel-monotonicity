/-
Differentiate a jointly smooth compactly supported family against an arbitrary continuous weight.
-/
import PolarHeat.CompactTranslation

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

def part (A : ℝ → V → ℝ) (t : ℝ) (x : V) := deriv (fun s => A s x) t

variable {A : ℝ → V → ℝ} {S : Set V} {w : V → ℝ}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma part_deriv (h : ContDiffAt ℝ 1 (Function.uncurry A) (t,x)) :
    HasDerivAt (fun s => A s x) (part A t x) t ∧
    part A t x = D (1,(0:V)) (Function.uncurry A) (t,x) := by
  have hd : HasDerivAt (fun s => A s x) (D (1,(0:V)) (Function.uncurry A) (t,x)) t :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry A) (l' := fderiv ℝ (Function.uncurry A) (t,x)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact ⟨hd.differentiableAt.hasDerivAt,hd.deriv⟩

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma part_continuous (h : ∀ᶠ s in 𝓝 t, ∀ x, ContDiffAt ℝ 1 (Function.uncurry A) (s,x))
    (x : V) : ContinuousAt (Function.uncurry (part A)) (t,x) := by
  apply ContinuousAt.congr (f := D (1,(0:V)) (Function.uncurry A))
  · exact (h.self_of_nhds x |>.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [continuousAt_fst.eventually h] with p hp
  exact (part_deriv (hp p.2)).2.symm

theorem compact_param (hw : Continuous w) (hs : IsCompact S)
    (ho : ∀ u x, x ∉ S → A u x = 0)
    (h : ∀ᶠ s in 𝓝 t, ∀ x, ContDiffAt ℝ 1 (Function.uncurry A) (s,x)) :
    Integrable (fun x => w x * A t x) ∧
    Integrable (fun x => w x * part A t x) ∧
    HasDerivAt (fun s => ∫ x, w x * A s x) (∫ x, w x * part A t x) t := by
  have hi : ∀ᶠ s in 𝓝 t, Integrable (fun x => w x * A s x) := by
    filter_upwards [h] with s h'
    have hc : Continuous (A s) := continuous_iff_continuousAt.mpr
      fun x => (h' x).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact ((hw.mul hc).continuousOn.integrableOn_compact hs).integrable_of_forall_notMem_eq_zero
      fun x hx => by rw [Pi.mul_apply,ho s x hx,mul_zero]
  let J := fun p : ℝ × V => w p.2 * part A p.1 p.2
  have hc : ∀ᶠ s in 𝓝 t, ∀ x, ContinuousAt J (s,x) := by
    filter_upwards [h.eventually_nhds] with s h' x
    exact (hw.continuousAt.comp continuousAt_snd).mul (part_continuous h' x)
  obtain ⟨δ,hδ,hc'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.and h)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t δ).prod hs).exists_bound_of_continuousOn
    (f := J) (fun z hz => ((hc' hz.1).1 z.2).continuousWithinAt)
  have he : Continuous (fun x => w x * part A t x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc.self_of_nhds x).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  refine ⟨hi.self_of_nhds,hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => w x * A s x) (F' := fun s x => w x * part A s x)
    (bound := S.indicator fun _ => M)
    (closedBall_mem_nhds _ hδ) (hi.mono fun _ hi => hi.aestronglyMeasurable)
    hi.self_of_nhds he.aestronglyMeasurable (Eventually.of_forall ?_)
    ((integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet)
    (Eventually.of_forall fun x s hs => ((part_deriv ((hc' hs).2 x)).1.const_mul _))⟩
  intro x s ht
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact hM (s,x) ⟨ht,hx⟩
  rw [Set.indicator_of_notMem hx,part,show (fun t => A t x) = fun _ => 0 from
    funext fun z => ho z x hx]
  simp
end
end PolarHeat.Stratum
