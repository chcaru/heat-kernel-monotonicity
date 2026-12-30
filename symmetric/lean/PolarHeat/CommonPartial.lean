/-
Explicit common derivative of T at the two-representative point.
-/
import PolarHeat.SinglePartial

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

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

def threshold (n : ℕ) := ((n:ℝ)-1)*sin (π/(2*n))

def common (n : ℕ) := -(2*π*sin (2*π*gap n)) * (-1+threshold n)

lemma gap_cos (hn : 2 ≤ n) : cos (2*π*gap n) = sin (π/(2*n)) := by
  rw [← cos_pi_div_two_sub]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  congr 1
  rw [gap]
  field_simp
  ring

variable (h : Chart r f)
include h

lemma cosine_center (i) : cosine r f (center f) i = if i = 0 then -1 else cos (2*π*gap n) := by
  rw [cosine,value h]
  split
  · rw [show 2*π*(1/2-gap n+gap n) = π by ring,cos_pi]
  rw [zero_add]

lemma cos_total : ∑ j,cosine r f (center f) j = -1+n*cos (2*π*gap n) := by
  let a := cos (2*π*gap n)
  have he (j) : cosine r f (center f) j = a + (if j = 0 then -1-a else 0) := by
    rw [cosine_center h];dsimp [a];split <;> ring
  simp [he,sum_add_distrib,a]
  ring

lemma common_partial (hn : 2 ≤ n) (i) :
    HasDerivAt (fun t : ℝ => mixedSum r f (center f + t • f i))
      (if i = 0 then 0 else common n) 0 := by
  have hu := mixed_partial h i (center f)
  rw [cos_total h,cosine_center h,single,value h] at hu
  split_ifs at hu ⊢ with hi
  · rwa [show 2*π*(1/2-gap n+gap n) = π by ring,sin_pi,mul_zero,neg_zero,zero_mul] at hu
  rw [zero_add,gap_cos hn] at hu
  convert! hu using 1
  unfold common threshold
  ring

end Full

end
end PolarHeat.ClassicalType
