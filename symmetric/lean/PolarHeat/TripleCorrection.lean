/-
The three active pairs give identical corrections to the sum of the single-coordinate slopes.
-/
import PolarHeat.WallSlope
import PolarHeat.SignedFoot

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def tripod := 2 * fSlope (1/3) - fSlope (2/3)

def weight (j k i : Fin (n+1)) : ℝ := if i ∈ ({0,j,k} : Finset _) then 1 else 0

def singleSlope (r : ℝ) (f : Fin (n+1) → V) (j k : Fin (n+1)) (i) :=
  slopeTest (point f j k) (direction f j k) (rescale r (f i))

def Three (x v : V) (u : ℝ) (a : V) : Prop :=
  (u = 0 ∧ ⟪a,x⟫ = 0 ∧ ⟪a,v⟫ = 0) ∨
  (u = 1 ∧ ⟪a,x⟫ = 2/3 ∧ ⟪a,v⟫ = -1) ∨
  (u = 1 ∧ ⟪a,x⟫ = 1/3 ∧ ⟪a,v⟫ = 1)

lemma correction {v a b : V} {u w : ℝ} (ha : Three x v u a) (hb : Three x v w b)
    (he : ⟪a,v⟫ = -1 → ⟪b,v⟫ ≠ -1) :
    pair (slopeTest x v) a b = 2 * (slopeTest x v a + slopeTest x v b - tripod*u*w) := by
  rw [pair,slope_sub,slope_add,slopeTest,slopeTest,tripod]
  rcases ha with ⟨rfl,hx,hv⟩|⟨rfl,hx,hv⟩|⟨rfl,hx,hv⟩ <;>
    rcases hb with ⟨rfl,hy,hw⟩|⟨rfl,hy,hw⟩|⟨rfl,hy,hw⟩ <;>
    first | exact (he hv hw).elim |
      (rw [hx,hv,hy,hw];norm_num [fSlope_neg,f_zero] <;> ring)

lemma Chart.three (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) (i) :
    Three (point f j k) (direction f j k) (weight j k i) (rescale r (f i)) ∧
    (entry r f (direction f j k) i = -1 ↔ i = 0) := by
  by_cases hi : i = 0
  · subst i
    simp [Three,entry,weight,point,direction,inner_add_right,inner_neg_right,real_inner_smul_right,
      h.dual,Ne.symm hj,Ne.symm hk]
    norm_num
  by_cases hij : i = j
  · subst i
    simp [Three,entry,weight,point,direction,inner_add_right,inner_neg_right,real_inner_smul_right,
      h.dual,hj,he]
    norm_num
  by_cases hik : i = k
  · subst i
    simp [Three,entry,weight,point,direction,inner_add_right,inner_neg_right,real_inner_smul_right,
      h.dual,hk,Ne.symm he]
    norm_num
  simp [Three,entry,weight,point,direction,inner_add_right,inner_neg_right,real_inner_smul_right,
      h.dual,hi,hij,hik]
end
end PolarHeat.ClassicalType
