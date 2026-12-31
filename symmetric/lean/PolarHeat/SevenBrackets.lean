/-
The bracket of two nonopposite root shifts, including the zero cases.
-/
import PolarHeat.SevenStringTest
import PolarHeat.CommutatorCalculus

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma jump_bracket (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a)
    (h : x ≠ -y) :
    ⁅jump a x,jump a y⁆ = if ⟪x,y⟫ = -1 then eps a x y • jump a (x+y) else 0 := by
  by_cases h₀ : x = y
  · subst y
    rw [real_inner_self_eq_norm_sq,root_size g hx,if_neg (by norm_num : (2:ℝ) ≠ -1),
      Ring.lie_def,sub_self]
  ext i j
  rw [Ring.lie_def,Matrix.sub_apply,double_jump g hx hy,double_jump g hy hx,add_comm y x]
  by_cases e : i.val = j.val+(x+y)
  · obtain ⟨d,b,c⟩ := string_options g hx hy j (e ▸ i.property)
    rcases root_angle g hx hy h₀ h with r|r|r
    · have m := eps_swap g (root_lattice hx) (root_lattice hy) (b := -1) (by simpa using r)
      norm_num at m
      rw [if_pos r,Matrix.smul_apply,smul_eq_mul]
      by_cases h' : j.val+y ∈ nodes a
      · rw [if_pos h',if_neg (fun t => (d r).mp t h'),sub_zero]
      rw [if_neg h',if_pos ((d r).mpr h'),m]
      ring
    · have m := eps_swap g (root_lattice hx) (root_lattice hy) (b := 0) (by simpa using r)
      norm_num at m
      rw [if_pos (b r).1,if_pos (b r).2,if_neg (by rw [r];norm_num),m,sub_self]
      rfl
    exact (c r).elim
  split_ifs <;> simp [jump_entry,e]

end
end PolarHeat.Seven
