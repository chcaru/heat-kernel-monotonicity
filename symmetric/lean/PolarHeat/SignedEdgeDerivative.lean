/-
The three exact derivatives at one third.
-/
import PolarHeat.SpinTrack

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

open Harmonic

lemma first_cos :
    HasDerivAt (fun u : ℝ => cos (2*π*u)) (-(π*√3)) (1/3) := by
  have e := ((hasDerivAt_id' (1/3:ℝ)).const_mul (2*π)).cos
  rw [show 2*π*(1/3) = π-π/3 by ring,sin_pi_sub,sin_pi_div_three] at e
  convert! e using 1
  ring

lemma third_cube :
    HasDerivAt (fun u : ℝ => -(cos (π*u))^3) (3*π*√3/8) (1/3) := by
  have e := (((hasDerivAt_id' (1/3:ℝ)).const_mul π).cos.pow 3).neg
  rw [show π*(1/3) = π/3 by ring,cos_pi_div_three,sin_pi_div_three] at e
  convert! e using 1
  norm_num
  ring

lemma Chart.vector_derivative (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    HasDerivAt (fun u => axesSum r f 1 (track f j k u)) (-(3*π*√3)) (1/3) := by
  simp_rw [h.vector_track hj hk he]
  convert! (first_cos.const_mul 3).const_add ((n:ℝ)-2) using 1
  ring

lemma Chart.mixed_derivative (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    HasDerivAt (fun u => mixedSum r f (track f j k u)) (-(3*((n:ℝ)-3)*π*√3)) (1/3) := by
  simp_rw [h.mixed_track hj hk he]
  have ht := (((first_cos.pow 2).const_mul 3).add
    (first_cos.const_mul (3*((n:ℝ)-2)))).add_const (((n:ℝ)-2)*(n-3)/2)
  simp only [show 2*π*(1/3) = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at ht
  convert! ht using 1
  norm_num
  ring

lemma Chart.selected_derivative (h : Chart r f) (hn : 3 ≤ n) (hc : Even (n+1))
    (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    HasDerivAt (fun u => spinSum r f (track f j k u)) (2^n*(3*π*√3/8)) (1/3) := by
  simp_rw [h.selected_track hn hc hj hk he]
  exact third_cube.const_mul _

end
end PolarHeat.ClassicalType
