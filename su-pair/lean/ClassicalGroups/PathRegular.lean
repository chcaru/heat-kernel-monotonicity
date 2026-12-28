/-
Real analytic ambient extensions of the heat density and its trace homotopy.
-/
import ClassicalGroups.Neighborhood

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ}

theorem spatial (ht : 0 < t) : Regular ⊤ (M.heat t 1) := by
  have hs : ContDiff ℝ ⊤ (star : Op E → Op E) := (starL' ℝ (A := Op E)).contDiff
  have hb : ContDiff ℝ ⊤ (blockOp (E := E)) :=
    ((contDiff_const (c := (1/4:ℂ))).smul ((contDiff_id.add hs).add
      (contDiff_const (c := 2 • (1:Op E)))))
  let u : Op E → Coord M.r := fun A i =>
    realTr (blockOp A ^ (i.val+1)) / 2 - M.G.extra / 2
  have hu : ContDiff ℝ ⊤ u := contDiff_pi.mpr (fun i =>
    ((realTr.contDiff.comp (hb.pow (i.val+1))).div_const _).sub contDiff_const)
  have hl : ContDiff ℝ ⊤ (lifted (r := M.r) M.G t) :=
    contDiff_const.mul (collect_all.comp (array_all M.G ht))
  refine ⟨_,hl.comp hu,fun P => ?_⟩
  rw [M.heat_lift ht,inv_one,one_mul]
  rfl

theorem path_reg (ht : 0 < t) (s : ℝ) : Regular ⊤ (M.deform t s) := by
  obtain ⟨F,hF,e⟩ := M.spatial ht
  refine ⟨fun A => (1-s) * realTr A + s * F A,?_,fun P => ?_⟩
  · exact (contDiff_const.mul realTr.contDiff).add (contDiff_const.mul hF)
  simp only [e]
  rfl
end Model

end Polar
end
end HeatKernel.ClassicalGroups
