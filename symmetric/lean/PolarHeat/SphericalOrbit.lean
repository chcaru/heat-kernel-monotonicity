/-
The ordinary unit sphere parametrizes all orbit points. Relative logarithms attain precisely its arc length.
-/
import PolarHeat.SphereRepresentatives
import PolarHeat.FullCosineRule

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

open Module

variable {M} (g : M.Spherical D r) [FiniteDimensional ℝ T]
include g

open Round
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nonempty (UnitVec D)] (f : Round.Frames E D) (x : UnitVec E)
    (hd : 2 ≤ finrank ℝ D)
include hd

theorem Spherical.angle_to (u : UnitVec D) (s : ℝ) (y : UnitVec E) :
    M.AtAngle D r (M.travel (-(s • Round.Frames.radiusVector r u : D) : D)
      (M.point (f.longitude x r y))) ⟪(f.circle x u s).val,y.val⟫ := by
  let v := f.directionAt x y
  have hn (v : UnitVec D) : ‖((Frames.radiusVector r v : D) : T)‖ = r := by
    change ‖r • v.val‖ = _
    rw [norm_smul,Real.norm_of_nonneg g.pos.le,v.property,mul_one]
  have he : ⟪((Frames.radiusVector r u : D) : T),((Frames.radiusVector r v : D) : T)⟫ =
      ⟪u.val,v.val⟫ * r^2 := by
    change ⟪r • u.val,r • v.val⟫ = _
    rw [real_inner_smul_left,real_inner_smul_right]; ring
  have hh := g.cosine hd (Frames.radiusVector r u).property (Frames.radiusVector r v).property
    (hn u) (hn v) he (-s) (t := Round.angle x y) ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [neg_smul,← f.dot,show f.circle x v (Round.angle x y) = y from f.decode x y] at hh
  exact hh

theorem Spherical.arc (y z : UnitVec E) :
    ∃ a ∈ D, M.point a = M.travel (-(f.longitude x r y : T)) (M.point (f.longitude x r z)) ∧
      ‖a‖ = Round.arc r y z := by
  have he := g.angle_to f x hd (f.directionAt x y) (Round.angle x y) z
  rw [f.decode] at he
  exact he

theorem Spherical.onto (hv : v ∈ D) :
    ∃ y, M.point (f.longitude x r y) = M.point v := by
  let a : D := ⟨v,hv⟩
  obtain ⟨u,hu⟩ := direction a
  let s := ‖a‖ / r
  have hs : s • Frames.radiusVector r u = a := by
    rw [Frames.radiusVector,smul_smul,show s*r = ‖a‖ from div_mul_cancel₀ _ g.pos.ne',hu]
  let y := f.circle x u s
  have hm := g.angle_to f x hd u s y
  rw [hs,show f.circle x u s = y from rfl,real_inner_self_eq_norm_sq,y.property,one_pow,
    AtAngle,arccos_one,mul_zero] at hm
  obtain ⟨z,_,he,hn⟩ := hm
  rw [norm_eq_zero.mp hn,M.point_zero] at he
  have hx := congrArg (M.travel v) he
  change M.point v = M.travel v (M.travel (-v) (M.point (f.longitude x r y))) at hx
  rw [M.travel_neg,← mul_apply_eq_comp,(M.unitary (M.travel_mem v)).1] at hx
  exact ⟨y,hx.symm⟩

end SymmetricPair
end
end PolarHeat
