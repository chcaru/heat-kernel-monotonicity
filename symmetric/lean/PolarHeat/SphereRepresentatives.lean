/-
Great-circle coordinates for an arbitrary Euclidean model of the sphere's tangent plane.
-/
import PolarHeat.SphereDirection

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem unit_exists [FiniteDimensional ℝ E] (hd : 0 < finrank ℝ E) :
    Nonempty (UnitVec E) := by
  haveI := finrank_pos_iff.mp hd
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:E))).mpr zero_le_one
  exact ⟨x,by simpa [Metric.mem_sphere] using hx⟩

theorem frames_of_rank [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : finrank ℝ E = finrank ℝ F + 1) : Nonempty (Frames E F) := by
  obtain ⟨s⟩ := planes E
  let b := stdOrthonormalBasis ℝ F
  let e : Fin (finrank ℝ F) ≃ Fin (finrank ℝ E - 1) := finCongr (by omega)
  exact ⟨⟨fun x => (b.reindex e).repr.trans (s.basis x)⟩⟩

namespace Frames
variable (s : Frames E F) (x : UnitVec E)

theorem dot (a b : UnitVec F) (u v : ℝ) :
    ⟪(s.circle x a u).val,(s.circle x b v).val⟫ =
      cos v * cos (-u) - ⟪a.val,b.val⟫ * sin v * sin (-u) := by
  simp only [circle,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,x.property,s.perp,real_inner_comm x.val (s.up x a.val),
    (s.up x).inner_map_map,cos_neg,sin_neg]
  ring

variable [Nonempty (UnitVec F)]
def directionAt (y : UnitVec E) : UnitVec F := (s.circle_to x y).choose

def radiusVector (r : ℝ) (u : UnitVec F) := r • u.val

def longitude (r : ℝ) (y : UnitVec E) : F :=
  angle x y • radiusVector r (s.directionAt x y)

theorem decode (y : UnitVec E) : s.circle x (s.directionAt x y) (angle x y) = y :=
  (s.circle_to x y).choose_spec

end Frames
end
end PolarHeat.Round
