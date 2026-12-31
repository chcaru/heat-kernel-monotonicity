/-
The nonzero weight class acts by a half turn on all 56 complex coordinates.
-/
import PolarHeat.SevenColumns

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

lemma base_angle (g : Diagram 1 a) (i : Node a) :
    ∃ z : ℤ, ⟪(scale a)⁻¹ • base (axes a),i.val⟫ = π + (z:ℝ)*(2*π) := by
  have h (x) (hx : x ∈ Set.range a) : ∃ z : ℤ, ⟪base a,x⟫ = z := by
    obtain ⟨j,rfl⟩ := hx
    rw [real_inner_comm]
    exact node_integral g (base_mem a) j
  obtain ⟨z,hz⟩ := TypeA.integral_span h (node_diff g i.property)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,node_size g (base_mem a)] at hz
  refine ⟨z+1,?_⟩
  rw [scaled_base,real_inner_smul_left,real_inner_smul_left,period,
    show ⟪base a,i.val⟫ = z + 3/2 by linarith,Int.cast_add,Int.cast_one]
  have hs := scale_pos g
  field_simp
  ring

lemma base_turn (g : Diagram 1 a) (i : Node a) :
    Real.cos ⟪(scale a)⁻¹ • base (axes a),i.val⟫ = -1 ∧
    Real.sin ⟪(scale a)⁻¹ • base (axes a),i.val⟫ = 0 := by
  obtain ⟨z,hz⟩ := base_angle g i
  rw [hz,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,cos_pi,sin_pi]
  exact ⟨rfl,rfl⟩

end
end PolarHeat.Seven
