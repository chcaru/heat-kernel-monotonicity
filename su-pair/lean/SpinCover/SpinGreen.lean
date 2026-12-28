/-
Integration by parts and the Green identity for twice differentiable functions on the cover.
-/
import SpinCover.SpinPairing

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem haar_time {u v : ℝ → GroupEl n → ℝ} {t : ℝ} {S : Set ℝ} (hs : S ∈ 𝓝 t)
    (hu : ∀ s ∈ S, Continuous (u s))
    (hv : ∀ s ∈ S, ∀ x, ContinuousAt (Function.uncurry v) (s,x))
    (h : ∀ s ∈ S, ∀ x, HasDerivAt (fun r => u r x) (v s x) s) :
    HasDerivAt (fun s => ∫ x, u s x ∂haar n) (∫ x, v t x ∂haar n) t := by
  have ht := mem_of_mem_nhds hs
  obtain ⟨U,hus,ho,hu'⟩ := mem_nhds_iff.mp hs
  obtain ⟨K,hc,hk',hsub'⟩ := exists_compact_subset ho hu'
  have hk := mem_interior_iff_mem_nhds.mp hk'
  have hsub := hsub'.trans hus
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_univ (X := GroupEl n))).exists_bound_of_continuousOn
    (f := Function.uncurry v) (fun p hp => (hv _ (hsub hp.1) p.2).continuousWithinAt)
  have hct : Continuous (v t) := continuous_iff_continuousAt.mpr fun x =>
    (hv t ht x).comp (x := x) (f := fun y => (t,y)) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haar n)
    (F := u) (F' := v) (bound := fun _ => B) hk ?_ (integrable (hu t ht))
    hct.aestronglyMeasurable ?_ (integrable_const B) ?_).2
  · exact Filter.eventually_of_mem hs fun s h => (hu s h).aestronglyMeasurable
  · exact ae_of_all _ fun x s h => hB (s,x) ⟨h,Set.mem_univ _⟩
  · exact ae_of_all _ fun x s h' => h s (hsub h') x

theorem HasField.zero_mean {u : Space n} (h : HasField f X u) : (∫ x, u x ∂haar n) = 0 := by
  have H := haar_time (u := fun s x => f (x * move X s))
    (v := fun s x => u (x * move X s)) (S := Set.univ) (t := 0) univ_mem
    (fun _ _ => f.continuous.comp (continuous_id.mul continuous_const))
    (fun _ _ _ => (u.continuous.comp
      (continuous_snd.mul ((move_cont X).comp continuous_fst))).continuousAt)
    (fun s _ x => h x s)
  simp only [move_zero,mul_one,integral_mul_right_eq_self] at H
  exact H.unique (hasDerivAt_const _ _)

theorem HasField.parts {u v : Space n} (hf : HasField f X u) (hh : HasField h X v) :
    pairing u h = -pairing f v := by
  have he := (hf.mul hh).zero_mean
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply] at he
  rw [integral_add (prod_int u h) (prod_int f v)] at he
  exact eq_neg_of_add_eq_zero_left he

def Twice (f : Space n) := ∀ X : Tangent n, HasField f X (field X f) ∧
  ∀ Y : Tangent n, HasField (field X f) Y (field Y (field X f))

theorem tower_twice (hf : f ∈ tower n m) : Twice f :=
  fun X => ⟨tower_field hf X,tower_field (field_mem hf X)⟩

theorem Frame.green (a : Frame n) (hf : Twice f) (hh : Twice h) :
    pairing (a.lap f) h = pairing f (a.lap h) := by
  simp only [Frame.lap,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [((hf _).2 _).parts (hh _).1,← neg_inj,neg_neg,← (hf _).1.parts ((hh _).2 _)]
end
end HeatKernel.Spin
