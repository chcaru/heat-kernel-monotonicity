/-
Restriction of any differentiable flat profile to the triple edge.
-/
import PolarHeat.SphereComponentGenerators

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι] in
lemma fork_path_deriv (R : ι → Factor V) (i j k : ι) {F : V → ℝ}
    (h : DifferentiableAt ℝ F (tip R i j k)) :
    HasDerivAt (fun u => F (forkPath R i j k u))
      (fderiv ℝ F (tip R i j k) (along R i j k)) (1/3:ℝ) := by
  have he : forkPath R i j k (1/3) = tip R i j k := by simp only [fork_line,sub_self,zero_smul,add_zero]
  have hh : HasDerivAt (forkPath R i j k) (along R i j k) (1/3:ℝ) := by
    have ht := (((hasDerivAt_id (1/3:ℝ)).sub_const (1/3)).smul_const
      (along R i j k)).const_add (tip R i j k)
    simpa only [id_eq,one_smul,show forkPath R i j k =
      fun u => tip R i j k + (u-1/3) • along R i j k from funext (fork_line R i j k)] using ht
  rw [← he] at h ⊢
  exact h.hasFDerivAt.comp_hasDerivAt _ hh

end
end PolarHeat.Deck
