/-
Independence of the orthonormal frame, and intrinsic second derivatives along lifted exponential rays.
-/
import SpinCover.SpinStrict

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem Jets.trace (J : Jets f) (a b : Frame n) : a.lap f = b.lap f := by
  have h : ∑ i, J.second (a.V i) (a.V i) = ∑ i, J.second (b.V i) (b.V i) := by
    calc
      _ = ∑ i, ∑ j, dot (a.V i) (b.V j) • J.second (b.V j) (a.V i) := by
        apply sum_congr rfl
        intro i _
        conv_lhs => arg 1; rw [← b.complete (a.V i)]
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,dot_symm (a.V _)]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        conv_rhs => arg 2; rw [← a.complete (b.V j)]
        rw [map_sum]
        simp only [map_smul]
  simpa only [J.two,Frame.lap] using h

theorem Fundamental.intrinsic (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n) (b : Frame n) :
    Fundamental b u := by
  have hh (t) (ht : 0 < t) : a.lap (u t) = b.lap (u t) := (p.jet hn he ht).some.trace a b
  refine ⟨⟨p.regular,p.joint,?_,?_⟩,p.source⟩
  · intro t ht g
    apply (p.operator t ht g).congr
    filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with q hq
    exact DFunLike.congr_fun (hh _ hq) _
  intro t ht g
  rw [← hh _ ht]
  exact p.time t ht g

theorem ray_first (h : Twice f) (g : GroupEl n) (X : Tangent n) :
    deriv (fun t => f (g * move X t)) 0 = field X f g :=
  ((h X).1.at_zero g).deriv

theorem ray_second (h : Twice f) (g : GroupEl n) (X : Tangent n) :
    deriv (deriv (fun t => f (g * move X t))) 0 = field X (field X f) g := by
  have he : deriv (fun t => f (g * move X t)) = fun t => field X f (g * move X t) :=
    funext fun t => ((h X).1 g t).deriv
  rw [he,((h X).2 X |>.at_zero g).deriv]
end
end HeatKernel.Spin
