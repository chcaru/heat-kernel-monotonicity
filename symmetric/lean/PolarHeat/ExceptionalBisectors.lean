/-
Convert the integer comparisons into the metric bisector inequalities.
-/
import PolarHeat.ExceptionalRay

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

theorem label_point (f : Frame r a w) (v : Ray n) (i) :
    label r a (v.point w) i = (v.b i:ℝ)/v.N := by
  unfold point combine label
  rw [real_inner_smul_right, inner_sum]
  have he (j) : ⟪rescale r (a i), w j⟫ = if i=j then 1 else 0 := f.dual _ _
  simp only [real_inner_smul_right,he]
  simp [inv_mul_eq_div]

theorem weight_point (v : Ray n)
    (hg : ∀ i j, ⟪w i,w j⟫ = r * (T.M i j:ℝ) / T.δ) (i) :
    ⟪w i,v.point w⟫ = r * (v.pairing (T.M i):ℝ) / (T.δ*v.N) := by
  rw [point,real_inner_smul_right,combine,inner_sum,eval,mul_sum,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right,hg]
  ring

theorem bisectors (h : v.Valid T) (c : Certified T) (d : Diagram r a) (i) :
    2 * ⟪weights T a i, v.point (weights T a)⟫ ≤ ‖weights T a i‖^2 := by
  have hp : 0 < (T.δ:ℝ) := by exact_mod_cast c.checked.δpos
  have hn : 0 < (v.N:ℝ) := by exact_mod_cast h.pos
  have he : 2*(v.pairing (T.M i):ℝ) ≤ v.N * (T.M i i:ℝ) := by exact_mod_cast h.bounds i
  rw [weight_point v (d.gram_dual c.checked c.orbits),← real_inner_self_eq_norm_sq,
    d.gram_dual c.checked c.orbits]
  field_simp
  nlinarith [d.pos]

end Ray

end
end PolarHeat.Exceptional
