/-
Angles in radians and diagonal coordinates in turns. These two
slices are orthogonal parametrizations of the traceless planes.
-/
import SmallRanks.Denominators
import MatrixHeat.Eigen

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians
open Complex (I)

abbrev Slice (n : ℕ) := ℝ → ℝ → Vec n

def pair : Slice 2 := fun x _ => ![x/(2*π),-x/(2*π)]
def triple : Slice 3 :=
  fun x y => ![(x+y)/(2*π),-2*y/(2*π),(y-x)/(2*π)]

variable {n : ℕ} {X : Slice n}

theorem pair0 (x y : ℝ) : pair x y 0 = x/(2*π) := rfl
theorem pair1 (x y : ℝ) : pair x y 1 = -x/(2*π) := rfl
theorem triple0 (x y : ℝ) : triple x y 0 = (x+y)/(2*π) := rfl
theorem triple1 (x y : ℝ) : triple x y 1 = -2*y/(2*π) := rfl
theorem triple2 (x y : ℝ) : triple x y 2 = (y-x)/(2*π) := rfl

theorem pair_zero (x y : ℝ) : ∑ i, pair x y i = 0 := by
  simp [Fin.sum_univ_two,pair,neg_div]

theorem triple_zero (x y : ℝ) : ∑ i, triple x y i = 0 := by
  simp [Fin.sum_univ_three,triple]
  ring

theorem phase_difference (x y : ℝ) :
    π * (x/(2*π) - y/(2*π)) = (x-y)/2 := by
  field_simp

theorem pair_delta (x y : ℝ) : delta (pair x y) = 2*I*(sin x:ℂ) := by
  rw [Geometric.sine_formula (pair_zero x y),Fin.prod_univ_two,
    show Ioi (0:Fin 2) = {1} by decide,show Ioi (1:Fin 2) = ∅ by decide,
    prod_singleton,prod_empty,mul_one]
  simp only [Geometric.factor,pair0,pair1,phase_difference]
  rw [show (x - -x)/2 = x by ring]

theorem triple_delta (x y : ℝ) :
    delta (triple x y) = (2*I)^3*((sin x * sin (high x y) * sin (low x y):ℝ):ℂ) := by
  rw [Geometric.sine_formula (triple_zero x y),Fin.prod_univ_three,
    show Ioi (0:Fin 3) = {1,2} by decide,show Ioi (1:Fin 3) = {2} by decide,
    show Ioi (2:Fin 3) = ∅ by decide,prod_insert (by decide),prod_singleton,prod_singleton,
    prod_empty,mul_one]
  simp only [Geometric.factor,triple0,triple1,triple2,phase_difference]
  rw [show (x+y - -2*y)/2 = high x y by unfold high;ring,
    show (x+y-(y-x))/2=x by ring,show (-2*y-(y-x))/2 = low x y by unfold low;ring]
  push_cast
  ring

theorem pair_linear (x y s : ℝ) : pair (s*x) (s*y) = s • pair x y := by
  funext i
  fin_cases i <;> simp [pair] <;> ring

theorem triple_linear (x y s : ℝ) : triple (s*x) (s*y) = s • triple x y := by
  funext i
  fin_cases i <;> simp [triple] <;> ring

theorem pair_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => pair p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [pair] <;> fun_prop

theorem triple_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => triple p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [triple] <;> fun_prop

end
end HeatKernel.FirstFoot.SmallRanks
