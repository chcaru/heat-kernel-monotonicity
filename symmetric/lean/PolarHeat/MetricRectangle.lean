/-
Basic distance identities in a binary metric product without regularity assumptions on either factor.
-/
import PolarHeat.SymmetricManifold

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

structure Rectangle (X A B : Type) [MetricSpace X] [MetricSpace A] [MetricSpace B] where
  e : X ≃ A × B
  square : ∀ x y, dist x y ^ 2 =
    dist (e x).1 (e y).1 ^ 2 + dist (e x).2 (e y).2 ^ 2

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

def swap : Rectangle X B A :=
  ⟨p.e.trans (Equiv.prodComm A B),fun x y => (p.square x y).trans (add_comm _ _)⟩

theorem fst_le (x y : X) : dist (p.e x).1 (p.e y).1 ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,p.square]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem horizontal (x y : X) :
    (p.e y).2 = (p.e x).2 ↔ dist (p.e x).1 (p.e y).1 = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,p.square,eq_comm,left_eq_add,
    sq_eq_zero_iff,dist_eq_zero]

theorem between (h : (p.e y).2 = (p.e x).2) (he : dist x z + dist z y = dist x y) :
    (p.e z).2 = (p.e x).2 := by
  have hm := (p.horizontal x y).mp h
  apply (p.horizontal x z).mpr
  linarith only [hm,he,p.fst_le x z,p.fst_le z y,dist_triangle (p.e x).1 (p.e z).1 (p.e y).1]

theorem corner (hx : (p.e x).1 = (p.e y).1) (hz : (p.e z).2 = (p.e y).2) :
    dist x z ^ 2 = dist x y ^ 2 + dist y z ^ 2 := by
  rw [p.square x z,p.square x y,p.square y z,hx,hz,dist_self,dist_self]
  ring

def project (x y : X) := p.e.symm ((p.e y).1,(p.e x).2)

theorem coord (x y : X) : p.e (p.project x y) = ((p.e y).1,(p.e x).2) :=
  p.e.apply_symm_apply _

theorem shorter (x y : X) : dist x (p.project x y) ≤ dist x y := by
  rw [← (p.horizontal x _).mp (by rw [p.coord]),p.coord]
  exact p.fst_le x y

end Rectangle
end
end PolarHeat
