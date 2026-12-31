/-
Use the signed coordinate labels for B₃, with s copies of each short direction and one copy of each long direction.
-/
import PolarHeat.GrassmannLongBrackets
import PolarHeat.RotationSimple
import PolarHeat.RotationFamily

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

abbrev Root := RotationGroup.Label 2 1

def short (s : ℕ) (i : Fin 3) := rescale size (axis s i)
def long (s : ℕ) (i j : Fin 3) (b : Bool) :=
  short s i + if b then short s j else -short s j

def root (s : ℕ) : Root → plane s
  | .inl p => short s p.1
  | .inr (p,b) => long s p.val.1 p.val.2 b

def factors (s : ℕ) (l : Root) : Factor (plane s) :=
  ⟨root s l,Sum.elim (fun _ => (s:ℝ)) (fun _ => 1) l,by cases l <;> simp⟩

lemma pair_short (s : ℕ) (i j) :
    ⟪short s i,axis s j⟫ = if i = j then 1 else 0 := (chart s).dual _ _

theorem pair_root (s : ℕ) (l : Root) (i : Fin 3) :
    ⟪root s l,axis s i⟫ = ⟪RotationGroup.vector l,steps 2 i⟫ := by
  rcases l with p|⟨p,b⟩
  · rw [root,pair_short,RotationGroup.vector,dual_pair]
  cases b <;> simp only [root,long,RotationGroup.vector,RotationGroup.direction,inner_add_left,
    inner_neg_left,pair_short,dual_pair,if_true,Bool.false_eq_true,if_false]

theorem nonzero (s : ℕ) (l : Root) : (factors s l).a ≠ 0 := by
  change root s l ≠ 0
  intro h
  have he := pair_root s l (RotationGroup.first l)
  rw [h,inner_zero_left,leading] at he
  exact zero_ne_one he

end Flat

end
end PolarHeat.ThreePlane
