/-
The determinant is the partition function for all integer tuples with Vandermonde squared divided by n!.
-/
import ClassicalGroups.MomentBank
import ClassicalGroups.Hankel

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


abbrev Config (n : ℕ) := Fin n → ℤ
def total (m : Config n) := ∑ i, coord (m i)
def volume (m : Config n) := (Matrix.vandermonde (coord ∘ m)).det ^ 2 / n.factorial
def weight (t : ℝ) (m : Config n) := volume m * exp (-t*∑ i, coord (m i)^2)

theorem determinant (n : ℕ) (ht : 0 < t) (z : ℝ) :
    HasSum (fun m : Config n => weight t m * exp (z*total m)) (hankel n t z) := by
  let W := fun k (i : Fin n) => exp (-t*coord k^2+z*coord k) * coord k^i.val
  let A := fun k (i : Fin n) => coord k^i.val
  let D := Matrix.of fun i j : Fin n => moment (lattice t) coord (i.val+j.val) z
  have he : D.det = hankel n t z := by
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
    unfold hankel block minor det
    congr 1
    ext i j
    have hr (k : Fin n) : (Fin.revPerm k).val = consecutive n k := by
      rw [Fin.revPerm_apply,Fin.val_rev,consecutive]
      omega
    simp only [D,Matrix.submatrix_apply,hr,Matrix.of_apply,Function.comp_apply,bank]
  have h (i j : Fin n) : HasSum (fun k => W k i * A k j) (D i j) := by
    refine ((scalar_tilts ht).sum (i.val+j.val) z).hasSum.congr_fun fun k => ?_
    simp only [term,W,A,exp_add,pow_add,lattice,coord]
    ring
  have hs := (ClassicalGroups.Six.binet_sum h).div_const (n.factorial:ℝ)
  rw [mul_div_cancel_left₀ _ (by positivity),he] at hs
  apply hs.congr_fun
  intro m
  have hW : (Matrix.of (W ∘ m)).det =
      (∏ i, exp (-t*coord (m i)^2+z*coord (m i))) * (Matrix.vandermonde (coord ∘ m)).det :=
    Matrix.det_mul_column _ _
  rw [hW,← Real.exp_sum,sum_add_distrib,← mul_sum,← mul_sum,Real.exp_add]
  change _ = _ * _ * (Matrix.vandermonde (coord ∘ m)).det / _
  unfold weight volume total
  ring

theorem joint_tilts (n : ℕ) (ht : 0 < t) : AllTilts (weight (n:=n) t) total :=
  fun z => (determinant n ht z).summable

theorem hankel_eq (n : ℕ) (ht : 0 < t) :
    hankel n t = moment (weight (n:=n) t) total 0 := by
  ext z
  simpa [moment,term] using (determinant n ht z).tsum_eq.symm

theorem hankel_pos (n : ℕ) (ht : 0 < t) (z : ℝ) : 0 < hankel n t z := by
  let v : Config n := fun i => i.val
  have hi : Function.Injective (coord ∘ v) := by
    intro i j h
    simpa only [Function.comp_apply,coord,v,Int.cast_inj,Int.ofNat_inj,Fin.val_inj] using h
  have hf := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  rw [← (determinant n ht z).tsum_eq]
  apply (determinant n ht z).summable.tsum_pos (i := v) (fun m => ?_)
  · unfold weight volume;positivity
  · unfold weight volume;positivity
end
end HeatKernel.FirstFoot.Ensemble
