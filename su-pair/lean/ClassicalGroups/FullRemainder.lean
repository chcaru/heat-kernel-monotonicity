/-
An exact second-order Taylor remainder, smooth in all parameters and natural for a linear group action.
-/
import ClassicalGroups.ChordAction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


def rem2 (f : V → ℝ) (v : V) : V →L[ℝ] Co V :=
  chord (fun w => chord f 0 w) 0 v

theorem rem2_smooth {f : E → V → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {u : E → V} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z => rem2 (f z) (u z)) := by
  let g := fun x y => chord (f x) 0 y
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    apply chord_smooth (g := fun z : E × V => f z.1) _ contDiff_const contDiff_snd
    exact hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact chord_smooth (g := g) hg contDiff_const hu

theorem rem2_exact {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (v : V) :
    f v = f 0 + fderiv ℝ f 0 v + rem2 f v v v := by
  have hc : ContDiff ℝ ∞ (fun w => chord f 0 w) :=
    chord_smooth (g := fun _ => f) (hf.comp contDiff_snd) contDiff_const contDiff_id
  have he := chord_eval hf 0 v
  rw [zero_add] at he
  unfold rem2
  rw [chord_eval hc,zero_add,chord_zero,_root_.sub_apply,he]
  ring

theorem rem2_equiv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f k : V → ℝ} (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k)
    (a : Rep G V) (g : G) (he : ∀ v, k (a.act g v) = f v) (v : V) :
    rem2 k (a.act g v) = (a.hom a.dual).act g (rem2 f v) := by
  have hc {F : V → ℝ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun w => chord F 0 w) :=
    chord_smooth (g := fun _ => F) (h.comp contDiff_snd) contDiff_const contDiff_id
  refine a.ext_on a.dual fun y => chord_equiv (hc hf) (hc hk) (a.act g) (a.dual.act g) ?_ v y
  exact fun w => a.ext_on Rep.scalar (fun z =>
    chord_equiv hf hk (a.act g) (ContinuousLinearMap.id ℝ ℝ) he w z)
end
end HeatKernel.ClassicalGroups.Matching
