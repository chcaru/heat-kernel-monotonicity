/-
One distinguished eigenvalue and an m-fold cluster. Negating a
traceless list lets us use the positive orientation of the extra column
in the winding determinant, for any integer lift of the edge.
-/
import FirstFoot.LatMatch
import FirstFoot.LatShape
import FirstFoot.LatInverse
import FirstFoot.EdgeCoeff

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Central
noncomputable section

open ThetaRows Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {m : ℕ} {j : ℤ} {D T t : ℝ}

def center (m : ℕ) (j : ℤ) (D : ℝ) := (j+D)/(m+1)

def turns (m : ℕ) (j : ℤ) (D : ℝ) : Vec (m+1) :=
  Fin.cons (D+j-center m j D) fun _ => -center m j D

def shifts (m : ℕ) (j : ℤ) : Fin (m+1) → ℤ := Fin.cons j fun _ => 0

def pattern (m : ℕ) : Orders (m+1) := Fin.cons 0 (consecutive m)

def single (m : ℕ) (D : ℝ) : Vec (m+1) := Fin.cons D fun _ => 0

theorem trace (m : ℕ) (j : ℤ) (D : ℝ) : ∑ i, turns m j D i = 0 := by
  simp [turns,Fin.sum_univ_succ,center]
  field_simp
  ring

theorem centered (m : ℕ) (j : ℤ) (D : ℝ) :
    Lattice.recenter (turns m j D) (shifts m j) (center m j D) = single m D := by
  funext i
  cases i using Fin.cases <;> simp [turns,shifts,single,Lattice.recenter]

theorem sum_shifts (m : ℕ) (j : ℤ) : ∑ i, shifts m j i = j := by
  simp [shifts,Fin.sum_univ_succ]

theorem complete (m : ℕ) (j : ℤ) (D : ℝ) :
    Complete (pattern m) (turns m j D) := by
  intro i k hk
  cases i using Fin.cases
  · simp [pattern] at hk
  next i =>
    simp only [pattern,Fin.cons_succ,consecutive] at hk
    let l : Fin m := ⟨m-1-k,by omega⟩
    refine ⟨l.succ,?_,?_⟩
    · simp [turns]
    · simp only [pattern,Fin.cons_succ,consecutive]
      have hl : l.val = m-1-k := rfl
      omega

theorem no_wall (m : ℕ) (j : ℤ) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∀ i : Fin m, ¬ wall (D+j-center m j D - (fun _ : Fin m => -center m j D) i) := by
  intro i
  simp only [sub_neg_eq_add,sub_add_cancel,wall_add]
  exact unit_wall hD.1 hD.2

theorem orders_turns (m : ℕ) (j : ℤ) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    orders (turns m j D) = pattern m := by
  rw [turns,orders_fresh _ _ (no_wall m j hD),orders_const,pattern]

end
end HeatKernel.FirstFoot.Central
