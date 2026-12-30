/-
The scale and block sizes for every covering degree at least four.
-/
import PolarHeat.SixCoordinates
import PolarHeat.CyclicPhases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

structure Sizes (n d k : ℕ) : Prop where
  large : 4 ≤ d
  multiple : d*k = n
  positive : 0 < k

def p (d : ℕ) : ℝ := 1/(d:ℝ)
def b (d : ℕ) : ℝ := (1-p d)/2

variable (g : Sizes n d k)
include g

lemma Sizes.lower : 4*k ≤ n := by rw [← g.multiple];exact Nat.mul_le_mul_right k g.large

lemma Sizes.ambient : 0 < n := by have := g.lower;have := g.positive;omega

lemma Sizes.shift : (n:ℝ)*p d = k := by
  have h : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := g.large;omega)
  rw [p,← g.multiple,Nat.cast_mul,← mul_div_assoc,mul_one,mul_div_cancel_left₀ _ h.ne']

lemma Sizes.small : 0 < p d ∧ p d ≤ 1/4 := by
  have he : 4 ≤ (d:ℝ) := by exact_mod_cast g.large
  have hp : 0 < (d:ℝ) := by linarith
  exact ⟨one_div_pos.mpr hp,one_div_le_one_div_of_le (by norm_num) he⟩

lemma Sizes.bpos : 0 < b d := by unfold b; linarith [g.small.2]

lemma Sizes.width : p d + b d < 1 := by unfold b; linarith [g.small.2]

end Blocks
end
end PolarHeat.TypeA
