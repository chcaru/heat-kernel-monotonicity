/-
Use the complete orbit certificates to evaluate every even test on the actual restricted roots.
-/
import PolarHeat.PositiveRepresentatives
import PolarHeat.ExceptionalLate
import PolarHeat.E6Orbits
import PolarHeat.E7Orbits
import PolarHeat.E8Orbits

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


omit [Fintype ι] in
lemma Restricted.common (h : Restricted r m a R) {i j}
    (hi : represents r a (R i).a l) (hj : represents r a (R j).a l) : i=j := by
  apply h.simple.distinct
  rcases hi with he|he <;> rcases hj with hf|hf <;> simp [he,hf]

theorem Diagram.rows (d : Diagram r a) (hr : Restricted r m a R)
    (ht : T.Checked) (ho : Orbits T) : Rows r m a T.roots R := by
  let h := d.frame ht ho
  choose b hb hk using hr.left ho d.pos
  intro g hg
  have hn : T.roots.Nodup := List.Nodup.of_append_right ho.roots.once
  rw [mass,← List.sum_toFinset _ hn,mul_sum]
  refine sum_bij (fun i _ => b i) (fun i _ => List.mem_toFinset.mpr (hb i)) ?_ ?_ ?_
  · intro i _ j _ he
    exact hr.common (hk i) (by rw [he];exact hk j)
  · intro l hl
    obtain ⟨i,hi⟩ := hr.right ho d.pos (List.mem_toFinset.mp hl)
    exact ⟨i,mem_univ _,h.unique ho (hb i) (List.mem_toFinset.mp hl) (hk i) hi⟩
  intro i _
  rw [hr.constant]
  rcases hk i with he|he
  · rw [he];rfl
  rw [he,hg]
  rfl

structure Certified (T : Table n) : Prop where
  checked : T.Checked
  orbits : Orbits T
  short : earlySum T.e T.roots ≠ 0
  long : lateSum T.e T.waves T.δ ≠ 0

theorem certified6 : Certified E6 := ⟨checked6,orbits6,early_six_pos.ne',late_six_neg.ne⟩
theorem certified7 : Certified E7 := ⟨checked7,orbits7,early_seven_neg.ne,late_seven_pos.ne'⟩
theorem certified8 : Certified E8 := ⟨checked8,orbits8,early_eight_pos.ne',late_eight_neg.ne⟩
end
end PolarHeat.Exceptional
