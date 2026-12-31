/-
Pair the two opposite outputs of a commutator to obtain elements of the real form, including the diagonal case.
-/
import PolarHeat.SevenAlgebra

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma bracket_pair (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a) :
    re _ (⁅jump a x,jump a y⁆ + ⁅jump a (-x),jump a (-y)⁆) ∈ alg a ∧
    im _ (⁅jump a x,jump a y⁆ - ⁅jump a (-x),jump a (-y)⁆) ∈ alg a := by
  by_cases h : y = -x
  · subst y
    rw [neg_neg,Bracket.flip (jump a (-x)),jump_opposite g hx,add_neg_cancel,map_zero,neg_neg,
      map_sub,map_neg]
    exact ⟨(alg a).zero_mem,(alg a).sub_mem ((alg a).neg_mem (H_mem a x)) (H_mem a x)⟩
  rw [jump_bracket g hx hy (by intro e; exact h (by rw [e,neg_neg])),
    jump_bracket g (root_neg hx) (root_neg hy) (by rwa [neg_neg,ne_comm]),inner_neg_left,
    inner_neg_right,neg_neg,eps_neg_left g (root_lattice hx),eps_neg_right g (root_lattice hy),
    ← neg_add]
  split
  next he =>
    have hm := root_add g hx hy he
    rw [← smul_add,← smul_sub,map_smul,map_smul]
    exact ⟨(alg a).smul_mem _ (P_mem hm),(alg a).smul_mem _ (Q_mem hm)⟩
  simp

end
end PolarHeat.Seven
