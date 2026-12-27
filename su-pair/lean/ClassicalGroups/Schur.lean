/-
Branching at the first coordinate for the Schur determinant in the
Newton basis. The identity holds also for zero and repeated coordinates.
-/
import ClassicalGroups.Elimination

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ} {R : Type*} [CommRing R]

def schur (K : Fin r → ℕ) (x : Fin r → R) : R := (Matrix.of (basis x ∘ K)).det

def interlace (K : Fin (r+1) → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun i : Fin r => Ico (K i.castSucc) (K i.succ))

theorem interlace_strict {K : Fin (r+1) → ℕ} (hk : StrictMono K)
    {L : Fin r → ℕ} (h : L ∈ interlace K) : StrictMono L := by
  intro i j hij
  have hi := mem_Ico.mp (Fintype.mem_piFinset.mp h i)
  have hj := mem_Ico.mp (Fintype.mem_piFinset.mp h j)
  have hh : i.succ ≤ j.castSucc := hij
  exact hi.2.trans_le ((hk.monotone hh).trans hj.1)

def powers (K : Fin (r+1) → ℕ) (L : Fin r → ℕ) (z : R) :=
  z^(K 0) * ∏ i, z^(K i.succ - 1 - L i)

theorem branch {K : Fin (r+1) → ℕ} (hk : StrictMono K) (x : Fin (r+1) → R) :
    schur K x = ∑ L ∈ interlace K, powers K L (x 0) * schur L (Fin.tail x) := by
  let w := fun i : Fin r => x 0 ^ (K i.succ - K i.castSucc)
  have hw (i : Fin r) : w i * basis x (K i.castSucc) 0 = basis x (K i.succ) 0 := by
    rw [basis_zero,basis_zero,← pow_add,Nat.sub_add_cancel (hk Fin.castSucc_lt_succ).le]
  let f := fun (i : Fin r) (k : ℕ) => x 0 ^ (K i.succ - 1 - k)
  have hf (i j : Fin r) : basis x (K i.succ) j.succ - w i * basis x (K i.castSucc) j.succ =
      ∑ k ∈ Ico (K i.castSucc) (K i.succ), f i k * basis (Fin.tail x) k j :=
    sub_eq_iff_eq_add'.mpr (basis_diff_sum x (hk Fin.castSucc_lt_succ).le j).symm
  unfold schur
  rw [det_reduced w _ hw]
  simp only [Matrix.of_apply,Function.comp_apply,basis_zero,hf]
  rw [det_sum_expansion f (basis (Fin.tail x)) (fun i : Fin r => Ico (K i.castSucc) (K i.succ)),
    mul_sum]
  refine sum_congr rfl fun L _ => ?_
  rw [← mul_assoc]
  rfl


theorem schur_unit (x : Fin r → R) : schur Fin.val x = 1 := by
  unfold schur
  rw [Matrix.det_of_lowerTriangular]
  · exact prod_eq_one fun i _ => basis_diag x _
  · exact fun _ _ h => basis_vanish x h

def oneBox (i : Fin r) : ℕ := if i.val + 1 = r then i.val + 1 else i.val

theorem oneBox_strict (r : ℕ) : StrictMono (@oneBox r) := by
  intro i j hij
  unfold oneBox
  split_ifs <;> omega

theorem oneBox_le (i : Fin r) : oneBox i ≤ r := by
  unfold oneBox
  split <;> omega

theorem schur_box (x : Fin (r+1) → R) : schur oneBox x = ∑ i, x i := by
  unfold schur
  rw [Matrix.det_of_lowerTriangular]
  · rw [prod_eq_single (Fin.last r)]
    · simp [oneBox,basis_last]
    · intro i _ hi
      have h : i.val + 1 ≠ r+1 := by
        contrapose! hi
        exact Fin.ext (Nat.succ.inj hi)
      simp only [Matrix.of_apply, Function.comp_apply, oneBox, if_neg h, basis_diag]
    · simp
  · intro i j h
    change i < j at h
    have h' : i.val + 1 ≠ r + 1 := by omega
    simpa only [Matrix.of_apply,Function.comp_apply,oneBox,if_neg h'] using
      basis_vanish x (k := i.val) (j := j) h

theorem schur_nn {K : Fin r → ℕ} (hk : StrictMono K) {x : Fin r → ℝ} (hx : 0 ≤ x) :
    0 ≤ schur K x := by
  induction r with
  | zero => simp [schur]
  | succ r ih =>
    rw [branch hk]
    apply sum_nonneg
    intro L h
    exact mul_nonneg (mul_nonneg (pow_nonneg (hx 0) _)
      (prod_nonneg fun i _ => pow_nonneg (hx 0) _))
      (ih (interlace_strict hk h) (show 0 ≤ Fin.tail x from fun i => hx i.succ))

theorem schur_mono {K : Fin r → ℕ} (hk : StrictMono K) {x y : Fin r → ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) : schur K x ≤ schur K y := by
  induction r with
  | zero => simp [schur]
  | succ r ih =>
    rw [branch hk,branch hk]
    apply sum_le_sum
    intro L hL
    have hl := interlace_strict hk hL
    have hx' : 0 ≤ Fin.tail x := fun i => hx i.succ
    have hn : 0 ≤ (y 0) := (hx 0).trans (h 0)
    apply mul_le_mul _ (ih hl hx' (show Fin.tail x ≤ Fin.tail y from fun i => h i.succ))
      (schur_nn hl hx') (mul_nonneg (pow_nonneg hn _) (prod_nonneg fun _ _ => pow_nonneg hn _))
    refine mul_le_mul (pow_le_pow_left₀ (hx 0) (h 0) _) ?_
      (prod_nonneg fun _ _ => pow_nonneg (hx 0) _) (pow_nonneg hn _)
    exact prod_le_prod (fun _ _ => pow_nonneg (hx 0) _)
      fun _ _ => pow_le_pow_left₀ (hx 0) (h 0) _
end
end HeatKernel.ClassicalGroups
