/-
Specification of the integer inputs. The inverse Cartan matrix and all coordinates of orbit weights use the common denominator δ.
-/
import PolarHeat.RootTotals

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


structure Table (n : ℕ) where
  δ : ℤ
  M : Fin n → Row n
  θ : Row n
  e : Position n
  first : Fin n
  second : Fin n
  roots : List (Row n)
  waves : List (Row n)

namespace Table
variable (T : Table n)

def orthogonality :=
  T.e.c * (T.e.u*T.M T.e.j T.e.i + T.e.v*T.M T.e.j T.e.j) -
    T.e.b * (T.e.u*T.M T.e.i T.e.i + T.e.v*T.M T.e.i T.e.j)

structure Checked : Prop where
  edge : T.e.Valid
  δpos : 0 < T.δ
  positive : ∀ i j, 0 < T.M i j
  large : ∀ i, T.δ < T.M i i
  foot : T.orthogonality = 0
  bounds : ∀ l ∈ T.roots, T.e.bounded l
  highest : T.θ ∈ T.roots
  left : T.θ T.e.i = T.e.c
  right : T.θ T.e.j = T.e.b

structure Data (r : ℝ) (a w : Fin n → V) (L Q : Submodule ℤ V) : Prop extends
    Frame r a w, Central r a L Q, Roots r a T.roots Q where
  gram : ∀ i j, ⟪w i,w j⟫ = r * (T.M i j:ℝ) / T.δ

variable {T}
variable (h : T.Data r a w L Q) (ht : T.Checked)
include h ht

lemma Data.orthogonal : ⟪T.e.direction w,T.e.point w⟫ = 0 := by
  have he := ht.foot
  have he' : (T.orthogonality:ℝ) = 0 := by exact_mod_cast he
  simp only [orthogonality,Int.cast_sub,Int.cast_add,Int.cast_mul] at he'
  simp only [Position.direction,Position.point,inner_sub_left,real_inner_smul_left,
    inner_add_right,real_inner_smul_right,h.gram]
  linear_combination ((T.e.N:ℝ)⁻¹*r/T.δ)*he'

lemma Data.central_only [FiniteDimensional ℝ V] [DiscreteTopology L]
    (hc : CentralTests R L Q) : L = Q := by
  have hδ : 0 < (T.δ:ℝ) := by exact_mod_cast ht.δpos
  refine no_extension h.toFrame h.toCentral ?_ ?_ hc
  · intro i j
    rw [h.gram]
    exact (div_pos (mul_pos h.pos (by exact_mod_cast ht.positive i j)) hδ).le
  intro i
  rw [h.gram,lt_div_iff₀ hδ]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast ht.large i) h.pos

theorem Data.foot [FiniteDimensional ℝ V] [DiscreteTopology Q] :
    Foot Q (T.e.point w) (T.e.direction w) :=
  h.toFrame.foot h.toCentral h.toRoots ht.edge ht.bounds ht.highest ht.left ht.right
    (h.orthogonal ht)

end Table
end
end PolarHeat.Exceptional
