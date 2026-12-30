/-
Each chord lies below the parabola, so the point passes even the full coweight tests.
-/
import PolarHeat.BlockVertices

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable (g : Sizes n d k)
include g

set_option maxHeartbeats 520000 in
lemma Sizes.below (hl : l ≤ n) : top d k l ≤ cap n l := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.ambient
  have hh : (l:ℝ) ≤ n := by exact_mod_cast hl
  have hd := g.shift
  rw [cap,le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))]
  rcases le_total l k with he|he
  · have h₁ : (l:ℝ) ≤ k := by exact_mod_cast he
    rw [top,min_eq_left he,min_eq_left (by omega : l ≤ 2*k),b]
    nlinarith [congrArg ((l:ℝ) * ·) hd]
  have h₁ : (k:ℝ) ≤ l := by exact_mod_cast he
  rcases le_total l (2*k) with ht|ht
  · have h₂ : (l:ℝ) ≤ 2*k := by exact_mod_cast ht
    rw [top,min_eq_right he,min_eq_left ht,b]
    nlinarith [congrArg ((l:ℝ) * ·) hd,congrArg ((k:ℝ) * ·) hd]
  have h₂ : 2*(k:ℝ) ≤ l := by exact_mod_cast ht
  rw [last_eq ht]
  nlinarith [congrArg ((l:ℝ)*·) hd]

theorem Sizes.cell (h : Frame r e) (lo : coroots e ≤ L) (hi : L ≤ weights e) :
    InCell L (assemble e (values d k)) := by
  haveI : NeZero n := ⟨g.ambient.ne'⟩
  have hc : atIndex r e (assemble e (values d k)) = values d k := funext (h.coordinates g.center)
  rw [h.sorted_cell lo hi (hc.symm ▸ g.order),hc]
  refine ⟨(g.spread _ _).le,fun a _ _ => ?_⟩
  rw [← before,partial_sum a.isLt.le]
  exact g.below a.isLt.le

end Blocks
end
end PolarHeat.TypeA
