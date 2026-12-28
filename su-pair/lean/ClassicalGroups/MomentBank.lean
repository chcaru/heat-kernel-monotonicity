/-
The reversed Hankel matrix and the first two derivatives of its determinant.
-/
import ClassicalGroups.LaplaceMoments

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def lattice (t : ℝ) (k : ℤ) := exp (-t*(k:ℝ)^2)
def coord (k : ℤ) : ℝ := k

theorem scalar_tilts (ht : 0 < t) : AllTilts (lattice t) coord := by
  intro z
  refine (Gaussian.atom_sum 0 0 0 z ht).congr fun k => ?_
  simp [Gaussian.atom,Gaussian.wave,coord,lattice,← exp_add,mul_comm z]

def bank (t z : ℝ) (a : Orders n) : Bank n :=
  fun i j => moment (lattice t) coord (i + a j) z
def block (t : ℝ) (a b : Orders n) (z : ℝ) := minor (bank t z b) a
def hankel (n : ℕ) (t : ℝ) := block t (consecutive n) (consecutive n)

theorem transposed (t : ℝ) (a b : Orders n) : block t a b = block t b a := by
  ext z
  rw [block,minor,det,← Matrix.det_transpose]
  congr 1
  ext i j
  exact congrArg (fun r => moment (lattice t) coord r z) (Nat.add_comm (a j) (b i))

theorem block_deriv (ht : 0 < t) (z : ℝ) (a : Orders (n+1)) :
    HasDerivAt (block t (consecutive (n+1)) a) (block t (top n (n+1)) a z) z := by
  unfold block
  rw [← first_order,step]
  simp only [shifted]
  refine differentiate (p := fun y => bank t y a ∘ consecutive (n+1))
    (d := fun i => bank t z a (consecutive (n+1) i + 1)) fun i => hasDerivAt_pi.mpr ?_
  intro j
  simp only [Function.comp_apply,bank,add_right_comm _ 1 (a j)]
  exact (scalar_tilts ht).deriv _ z

theorem first_deriv (ht : 0 < t) :
    deriv (hankel (n+1) t) = block t (consecutive (n+1)) (top n (n+1)) := by
  rw [transposed]
  exact funext fun z => (block_deriv ht z _).deriv

theorem second_deriv (ht : 0 < t) :
    deriv (deriv (hankel (n+1) t)) = block t (top n (n+1)) (top n (n+1)) := by
  rw [first_deriv ht]
  exact funext fun z => (block_deriv ht z _).deriv

theorem strip_bank (t z : ℝ) (n : ℕ) :
    strip ∘ bank t z (consecutive (n+1)) = bank t z (consecutive n) := by
  funext i j
  simp only [Function.comp_apply,strip,bank,cons_top n,top_succ]

theorem drop_bank (t z : ℝ) (n : ℕ) :
    drop ∘ bank t z (consecutive (n+2)) = bank t z (top n (n+1)) := by
  funext i j
  cases j using Fin.cases <;> simp [drop,bank,cons_top (n+1),cons_top n]


theorem bilinear (ht : 0 < t) (z : ℝ) (n : ℕ) :
    hankel (n+1) t z * deriv (deriv (hankel (n+1) t)) z -
      deriv (hankel (n+1) t) z ^ 2 = hankel n t z * hankel (n+2) t z := by
  let p := bank t z (consecutive (n+2))
  let u := strip ∘ p
  let v := drop ∘ p
  have he :
      minor u (consecutive (n+1)) * minor v (top n (n+1)) -
        minor u (top n (n+1)) * minor v (consecutive (n+1)) =
        minor (strip ∘ u) (consecutive n) * minor p (consecutive (n+2)) := by
    rw [cons_top (n+1),cons_top n,top_pair]
    simp only [minor,top_eq,pair_eq]
    exact jacobi (stack n p) (p n) (p (n+1))
  simp only [u,v,p,strip_bank,drop_bank] at he
  rw [second_deriv ht,first_deriv ht,sq]
  nth_rw 1 [← transposed t (top n (n+1)) (consecutive (n+1))]
  exact he
end
end HeatKernel.FirstFoot.Ensemble
