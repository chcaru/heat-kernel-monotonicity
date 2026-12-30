/-
An orientation-independent test for the rational part in the three exceptional systems.
-/
import PolarHeat.ExceptionalVertices
import PolarHeat.RationalFaceTest
import PolarHeat.DiagramMass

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

def reciprocalFactor (y : ℝ) := if y = 0 ∨ |y| = 1 then (0:ℝ) else 1/y

def rationalRoots (T : Table n) :=
  ((T.e.c:ℝ)*T.e.b)⁻¹ * evaluate (fun h => reciprocalFactor ((h:ℝ)/T.e.N))
    (collect T.e T.roots)

def ratio (q d v : V) := reciprocalFactor ⟪v,q⟫ * ⟪v,d⟫

lemma ratio_even (q d : V) : Function.Even (ratio q d) := by
  intro v
  simp [ratio,reciprocalFactor]
  split <;> ring

lemma ratio_sum (q d : V) (h : Restricted r m a R) :
    mass R (ratio q d) =
      m * ∑ i ∈ Stratum.varying R q, ⟪(R i).a,d⟫ / ⟪(R i).a,q⟫ := by
  rw [mass,Stratum.varying,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [ratio,reciprocalFactor,h.constant]
  split_ifs <;> first | (exfalso; tauto) | ring

end
end PolarHeat.Exceptional
