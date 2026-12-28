/-
Canonical sorted labels with no column of height zero.
-/
import ClassicalGroups.CostColumn

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

def canon (m : Reg n) : Counts n := fun k => if k.val = 0 then 0 else amounts m k

theorem canon_zero (m : Reg n) (k : Fin n) (h : k.val = 0) : canon m k = 0 :=
  if_pos h

theorem canon_draw (m : Reg n) : draw (canon m) = draw (amounts m) := by
  apply sum_congr rfl
  intro k _
  by_cases h : k.val = 0
  · have he : col k = 0 := by
      ext i
      simp [col,lower,h,left,Fin.lt_def]
    simp [he]
  rw [canon,if_neg h]

abbrev Row (n : ℕ) := Equiv.Perm (Fin n) × Counts n
def encode (m : Reg n) : Row n := (Tuple.sort m.val.val, canon m)
def values (v : Row n) : Shape n := (base n + draw v.2) ∘ v.1.symm

theorem encoded (m : Reg n) : ∃ c : ℤ, ∀ i, m.val.val i = values (encode m) i + c := by
  obtain ⟨c,hc⟩ := form m
  refine ⟨c,fun i => ?_⟩
  simp only [values,encode,canon_draw]
  have he := congrFun hc ((Tuple.sort m.val.val).symm i)
  simpa only [sorted,Function.comp_apply,Equiv.apply_symm_apply] using he

theorem encode_inj : Function.Injective (encode (n := n)) := by
  intro m l eq
  obtain ⟨c,hc⟩ := encoded m
  obtain ⟨b,hb⟩ := encoded l
  rw [eq] at hc
  exact Subtype.ext (same_label ⟨c-b,fun i => by rw [hc i,hb i];ring⟩)
end
end HeatKernel.FirstFoot.LateTime.Finite
