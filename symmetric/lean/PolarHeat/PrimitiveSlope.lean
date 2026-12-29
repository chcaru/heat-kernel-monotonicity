/-
Differentiate in the edge direction. Only three of the six long-root terms vary.
-/
import PolarHeat.SolveTransport

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



def along (x y z : ℝ) := -(-2*gp (x-y)-2*gp (x-z)+2*gp (y+z))/2

lemma g_along (h : active x) (a : ℝ) :
    HasDerivAt (fun t : ℝ => g (x+a*t)) (a * gp x) 0 := by
  have hh := (g_deriv h).comp_of_eq (0:ℝ)
    (((hasDerivAt_id' (0:ℝ)).const_mul a).const_add x) (by simp)
  simpa only [Function.comp_def,mul_one,one_mul,mul_comm a] using! hh

lemma primitive_along (h : Interior x y z) :
    HasDerivAt (fun t : ℝ => primitive (x-t) (y+t) (z+t)) (along x y z) 0 := by
  have hh := (((((g_along h.d (-2)).add (hasDerivAt_const 0 (g (x+y)))).add
    (g_along h.f (-2))).add (hasDerivAt_const 0 (g (x+z)))).add
    (hasDerivAt_const 0 (g (y-z)))).add (g_along h.i 2)
  refine (((hh.div_const 2).const_sub (14*π^2)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold along
    ring
  filter_upwards with t
  simp only [primitive,longs,Pi.add_apply]
  ring_nf

lemma continuous_along {α : Type} {l : Filter α} {u v w : α → ℝ}
    (hx : active (x-y)) (hy : active (x-z)) (hz : active (y+z))
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun s => along (u s) (v s) (w s)) l (𝓝 (along x y z)) :=
  (((((gp_continuous hx).tendsto.comp (hu.sub hv)).const_mul (-2)).sub
    (((gp_continuous hy).tendsto.comp (hu.sub hw)).const_mul 2)).add
    (((gp_continuous hz).tendsto.comp (hv.add hw)).const_mul 2)).neg.div_const 2
end
end PolarHeat.ClassicalType.Triple
