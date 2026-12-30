/-
The two radial evaluations for full periods are strictly negative.
-/
import PolarHeat.ExceptionalRadialSum
import PolarHeat.ExceptionalFootValues

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Ray
variable {v : Ray n} (f : Frame r a w) (h : v.Valid T)

theorem value6 :
    total six E6 = (4/3)*sine (1/6)-(5/3)*sine (1/3) ∧ total six E6 < 0 := by
  rw [total,bins6]
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,nsmul_eq_mul,term,
    show six.N = 6 by rfl,sine]
  norm_num
  rw [show 2*π*(1/6) = π/3 by ring,show 2*π*(1/3) = π-π/3 by ring,
    show 2*π*(1/2) = π by ring,show 2*π*(2/3) = π/3+π by ring]
  simp only [sin_pi_sub,sin_add_pi,sin_pi,sin_pi_div_three]
  constructor
  · ring
  linarith [show 0 < √3 by positivity]

theorem value7 :
    total seven E7 = 5/2-4*sine (3/8) ∧ total seven E7 < 0 := by
  rw [total,bins7]
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,nsmul_eq_mul,term,
    show seven.N = 8 by rfl,sine]
  norm_num
  rw [show 2*π*(1/4) = π/2 by ring,show 2*π*(3/8) = π-π/4 by ring,
    show 2*π*(5/8) = π/4+π by ring]
  simp only [sin_pi_sub,sin_add_pi,sin_pi_div_two,sin_pi_div_four]
  constructor
  · ring
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]

end Ray

end
end PolarHeat.Exceptional
