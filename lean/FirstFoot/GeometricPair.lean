/-
For the two real off-diagonal generators of a pair, match the
velocity by conjugation and compute the acceleration difference.
-/
import FirstFoot.GeometricOrbit
import FirstFoot.GeometricBlock
import FirstFoot.GeometricCotangent

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {i j : Fin n}

def matching (u : Vec n) (i j : Fin n) (c : ℂ) :=
  rotation i j (c * fraction (u i) (u j))

theorem matched (u : Vec n) (i j : Fin n) (c : ℂ) (h : ¬ Lattice.wall (u i-u j)) :
    matching u i j c = off i j
      (c * (zeta (u i) / (zeta (u j) - zeta (u i))))
      (conj c * (zeta (u j) / (zeta (u j) - zeta (u i)))) := by
  rw [matching,rotation,map_mul,← mul_neg,fraction_conj _ _ h,fraction]

theorem matched_velocity (u : Vec n) (i j : Fin n) (c : ℂ) (h : ¬ Lattice.wall (u i-u j)) :
    bracket (matching u i j c) (point u) = point u * rotation i j c := by
  have hd := distinct (u i) (u j) h
  rw [bracket,matched u i j c h,rotation,off_right,off_left,off_left,off_sub]
  congr 1 <;> field_simp
  ring

theorem pair_scalars {z w c : ℂ} (h : w - z ≠ 0) (hc : c * conj c = 1) :
    (z*c)*(-conj c) - ((c*(z/(w-z)))*(w*(-conj c)) - (z*c)*(conj c*(w/(w-z)))) =
      z*((z+w)/(w-z)) ∧
    (w*(-conj c))*c - ((conj c*(w/(w-z)))*(z*c) - (w*(-conj c))*(c*(z/(w-z)))) =
      w*(-((z+w)/(w-z))) := by
  constructor
  · field_simp
    linear_combination z*(z+w)*hc
  · field_simp
    linear_combination -w*(z+w)*hc

theorem pair_acceleration (u : Vec n) (hij : i ≠ j) (h : ¬ Lattice.wall (u i-u j))
    {c : ℂ} (hc : c * conj c = 1) :
    point u * rotation i j c * rotation i j c -
      bracket (matching u i j c) (point u * rotation i j c) =
    diagPair i j (zeta (u i) * ((drift (u i) (u j):ℂ) * (2*π*I)))
      (zeta (u j) * (-((drift (u i) (u j):ℂ) * (2*π*I)))) := by
  rw [bracket,matched u i j c h,rotation,off_left,off_product hij,off_product hij,off_product hij,
    diag_sub,diag_sub,← drift_formula _ _ h]
  have hs := pair_scalars (distinct (u i) (u j) h) hc
  rw [hs.1,hs.2]

end
end HeatKernel.FirstFoot.Geometric
