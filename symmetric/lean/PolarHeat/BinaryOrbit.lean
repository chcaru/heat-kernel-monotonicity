/-
Realize the intrinsic metric product with the two exponential images as subspaces.
-/
import PolarHeat.SummandPythagoras

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

def piece (D : Submodule ℝ T) : Set X := {x | ∃ v ∈ D, q.exp v = x}

def lift (a : q.piece D) : T := a.property.choose

theorem lift_mem (a : q.piece D) : q.lift a ∈ D := a.property.choose_spec.1

theorem lift_eq (a : q.piece D) : q.exp (q.lift a) = a := a.property.choose_spec.2

def base (D : Submodule ℝ T) : q.piece D := ⟨q.o,0,D.zero_mem,q.zero⟩

def coord (hv : v ∈ D) : q.piece D := ⟨q.exp v,v,hv,rfl⟩

def join (z : q.piece D × q.piece Dᗮ) : X := q.exp (q.lift z.1 + q.lift z.2)

variable [FiniteDimensional ℝ T] (s : M.Summand D) (d : Radial q D)
include s d

theorem join_dist (x y : q.piece D × q.piece Dᗮ) :
    dist (q.join x) (q.join y)^2 = dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  unfold join
  rw [s.pythagoras q d (q.lift_mem _) (q.lift_mem _) (q.lift_mem _) (q.lift_mem _),
    q.lift_eq,q.lift_eq,q.lift_eq,q.lift_eq]
  rfl

theorem join_apply (hv : v ∈ D) (hw : w ∈ Dᗮ) :
    q.join (q.coord hv,q.coord hw) = q.exp (v+w) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold join
  rw [s.pythagoras q d (q.lift_mem _) (q.lift_mem _) hv hw,q.lift_eq,q.lift_eq]
  simp [coord]

theorem join_bijective : Function.Bijective (q.join (D := D)) := by
  constructor
  · intro x y he
    have eq := q.join_dist s d x y
    rw [he,dist_self] at eq
    exact Prod.ext (dist_eq_zero.mp (by nlinarith [sq_nonneg (dist x.2 y.2)]))
      (dist_eq_zero.mp (by nlinarith [sq_nonneg (dist x.1 y.1)]))
  intro x
  obtain ⟨v,rfl,-⟩ := q.shortest x
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show v ∈ D ⊔ Dᗮ from by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection];trivial)
  exact ⟨_,q.join_apply s d ha hb⟩

def binary (s : M.Summand D) (d : Radial q D) : X ≃ q.piece D × q.piece Dᗮ :=
  (Equiv.ofBijective _ (q.join_bijective s d)).symm

theorem binary_dist (x y : X) :
    dist x y^2 = dist (q.binary s d x).1 (q.binary s d y).1^2 +
      dist (q.binary s d x).2 (q.binary s d y).2^2 := by
  rw [← q.join_dist s d]
  exact congrArg₂ (fun a b => dist a b ^ 2) ((q.binary s d).symm_apply_apply x).symm
    ((q.binary s d).symm_apply_apply y).symm

end Orbit
end SymmetricPair
end
end PolarHeat
