/-
The three entries of the first derivative table in the manuscript, including their signs.
-/
import PolarHeat.ExceptionalEdgeSum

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

def sine (p : ℝ) := sin (2*π*p)

theorem edge6 :
    parameter E6 = 1/5 ∧ edgeValue E6 = (5/3)*(sine (1/5)-2*sine (2/5)) ∧ edgeValue E6 < 0 := by
  simp only [parameter,edgeValue,show E6.e.c=1 by rfl,show E6.e.b=2 by rfl,
    show E6.e.u=1 by rfl,show E6.e.N=5 by rfl,show E6.δ=3 by rfl]
  norm_num
  rw [sine,sine,show 2*π*(1/5) = 2*(π/5) by ring,show 2*π*(2/5) = π-π/5 by ring,
    sin_pi_sub]
  have he := late_six
  have hs := late_six_neg
  rw [show E6.δ=3 by rfl] at he hs
  constructor <;> linarith

theorem edge7 :
    parameter E7 = 2/3 ∧ edgeValue E7 = (15/2)*sine (1/3)-6*sine (1/6) ∧ 0 < edgeValue E7 := by
  simp only [parameter,edgeValue,show E7.e.c=2 by rfl,show E7.e.b=2 by rfl,
    show E7.e.u=2 by rfl,show E7.e.N=6 by rfl,show E7.δ=2 by rfl]
  norm_num
  rw [sine,sine,show 2*π*(1/3) = π-π/3 by ring,show 2*π*(1/6) = π/3 by ring,
    sin_pi_sub,sin_pi_div_three]
  have he := late_seven
  have hs := late_seven_pos
  rw [show E7.δ=2 by rfl] at he hs
  constructor <;> linarith

theorem edge8 :
    parameter E8 = 1/4 ∧ edgeValue E8 = 56/3-(56/3)*sine (3/8)-8*sine (1/8) ∧
      edgeValue E8 < 0 := by
  simp only [parameter,edgeValue,show E8.e.c=2 by rfl,show E8.e.b=3 by rfl,
    show E8.e.u=1 by rfl,show E8.e.N=8 by rfl,show E8.δ=1 by rfl]
  norm_num
  rw [sine,sine,show 2*π*(3/8) = π-π/4 by ring,show 2*π*(1/8) = π/4 by ring,
    sin_pi_sub,sin_pi_div_four]
  have he := late_eight
  have hs := late_eight_neg
  rw [show E8.δ=1 by rfl] at he hs
  constructor <;> linarith

end
end PolarHeat.Exceptional
