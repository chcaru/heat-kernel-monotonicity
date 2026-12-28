/-
Changing one column of a special unitary frame, with continuous determinant correction.
-/
import ClassicalGroups.AnchorLoop

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

def col (k : Fin n) (P : SU n) := P.val.col k

def pass (j k : Fin n) (P : SU n) (v : Column n) :=
  repair j (slide (col k P) v * (slide (col k P) (col k P) * P.val))

theorem col_full (k : Fin n) (P : SU n) : Full (col k P) := by
  exact (col_dot P.property.1 k k).trans (if_pos rfl)

theorem pass_start (j k : Fin n) (P : SU n) : pass j k P (col k P) = P.val := by
  rw [pass,← mul_assoc,slide_start (col_full k P),one_mul,repair_eq _ P.property]

theorem pass_su (j k : Fin n) (P : SU n) (hv : Full y) (hn : col k P + y ≠ 0) :
    pass j k P y ∈ specialUnitaryGroup (Fin n) ℂ := by
  have hf := col_full k P
  exact repair_su j ((unitaryGroup (Fin n) ℂ).mul_mem (slide_unit hf hv hn)
    ((unitaryGroup (Fin n) ℂ).mul_mem (slide_unit hf hf (self_ne hf)) P.property.1))

theorem col_mul (A B : Mat n) (k : Fin n) : (A*B).col k = A *ᵥ (B.col k) := rfl

theorem pass_set {j k : Fin n} (hk : k ≠ j) (P : SU n) (hv : Full y)
    (hn : col k P + y ≠ 0) : (pass j k P y).col k = y := by
  have hf := col_full k P
  rw [pass,repair_col hk,col_mul,col_mul,← show col k P = P.val.col k from rfl,
    slide_column hf hf (self_ne hf),mulVec_neg,slide_column hf hv hn,neg_neg]

theorem pass_keep {i j k : Fin n} (hj : i ≠ j) (hk : i ≠ k) (P : SU n)
    (hp : col i P = axis i) (hy : y i = 0) :
    (pass j k P y).col i = axis i := by
  have ha : col k P i = 0 := col_orth P.property.1 hp hk
  rw [pass,repair_col hj,col_mul,col_mul,← show col i P = P.val.col i from rfl,hp,axis,
    slide_fix i ha ha,slide_fix i ha hy]

theorem col_cont (k : Fin n) : Continuous (col k) := by
  apply continuous_pi
  intro i
  simp only [col,col_apply]
  exact continuous_subtype_val.matrix_elem i k

theorem pass_cont {D : Type*} [TopologicalSpace D] (j k : Fin n)
    {p : D → SU n} {v : D → Column n} (hp : Continuous p) (hv : Continuous v)
    (hf : ∀ z, Full (v z)) (hn : ∀ z, col k (p z) + v z ≠ 0) :
    Continuous (fun z => pass j k (p z) (v z)) := by
  have hc := (col_cont k).comp hp
  have ha := slide_cont hc hv (fun z => price_ne (col_full _ _) (hf z) (hn z))
  have hb := slide_cont hc hc (fun z =>
    price_ne (col_full _ _) (col_full _ _) (self_ne (col_full _ _)))
  exact repair_cont (ha.mul (hb.mul (continuous_subtype_val.comp hp))) j
end
end HeatKernel.FirstFoot.Cover
