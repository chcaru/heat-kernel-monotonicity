/-
Read an unweighted E diagram via the signed reflection orbit of its simple roots.
-/
import PolarHeat.IrreducibleTable
import PolarHeat.CrystallographicRoots

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace EShapes
open Exceptional

variable (h : Arrangement R) (d : Diagram ρ p)

def Pattern (S : Set V) (ρ : ℝ) (p : Fin m → V) :=
  ∀ x, x ∈ S ↔ ∃ i, ρ • x ∈ Exceptional.support p i

theorem Pattern.simple (e : Pattern S ρ p) (i : Fin m) (hp : 0 < ρ) :
    ρ⁻¹ • p i ∈ S := by
  rw [e,smul_inv_smul₀ hp.ne']
  exact ⟨i,vertex i,.start,vertex_value ..⟩

include d in
theorem reflect_axis (i : Fin m) (x : V) :
    reflect (ρ⁻¹ • p i) x = Exceptional.reflection ρ (p i) x := by
  have hr := d.pos
  rw [reflect_eq,height_eq,norm_smul,mul_pow,d.self,Real.norm_of_nonneg (by positivity),
    real_inner_smul_right,smul_smul,Exceptional.reflection,real_inner_comm x]
  congr 2
  field_simp

end EShapes
end
end PolarHeat.Dynkin
