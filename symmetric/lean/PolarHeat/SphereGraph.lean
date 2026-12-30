/-
Projective hemisphere coordinates have an even inverse under the antipodal action.
-/
import PolarHeat.SphereFrames

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

def head (x : UnitVec E) (v : F) := x.val + s.up x v

lemma head_inner (x : UnitVec E) (v : F) : ⟪x.val,s.head x v⟫ = 1 := by
  rw [head,inner_add_right,s.perp,real_inner_self_eq_norm_sq,x.property]
  norm_num

lemma head_ne (x : UnitVec E) (v : F) : s.head x v ≠ 0 := by
  intro h
  have he := s.head_inner x v
  simp [h] at he

def graph (x : UnitVec E) (v : F) : UnitVec E :=
  ⟨‖s.head x v‖⁻¹ • s.head x v,by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (s.head_ne x v))]⟩

lemma graph_zero (x : UnitVec E) : s.graph x 0 = x := by
  ext
  simp [graph,head,x.property]

lemma side (x : UnitVec E) (v : F) :
    ⟪x.val,(s.graph x v).val⟫ = ‖s.head x v‖⁻¹ := by
  rw [graph,real_inner_smul_right,s.head_inner,mul_one]

lemma graph_pos (x : UnitVec E) (v : F) : 0 < ⟪x.val,(s.graph x v).val⟫ := by
  rw [s.side]
  exact inv_pos.mpr (norm_pos_iff.mpr (s.head_ne x v))

def plane (x : UnitVec E) (z : E) : F := ⟪x.val,z⟫⁻¹ • s.down x z

lemma plane_graph (x : UnitVec E) (v : F) : s.plane x (s.graph x v).val = v := by
  rw [plane,s.side,graph]
  simp only [map_smul]
  rw [inv_smul_smul₀ (inv_ne_zero (norm_ne_zero_iff.mpr (s.head_ne x v))),head,
    map_add,s.down_center,s.down_up,zero_add]

lemma graph_plane (h : 0 < ⟪x.val,y.val⟫) : s.graph x (s.plane x y.val) = y := by
  have he : s.head x (s.plane x y.val) = ⟪x.val,y.val⟫⁻¹ • y.val := by
    rw [head,plane,map_smul,s.up_down,smul_sub,inv_smul_smul₀ h.ne']
    abel
  apply Subtype.ext
  simp [graph,he,norm_smul,y.property,abs_of_pos h,smul_smul,h.ne']

lemma plane_neg (x : UnitVec E) (z : E) : s.plane x (-z) = s.plane x z := by
  simp [plane]
end Frames
end
end PolarHeat.Round
