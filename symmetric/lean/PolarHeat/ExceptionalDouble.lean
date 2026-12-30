/-
A dominant frequency other than a single fundamental weight costs more than twice the first price.
-/
import PolarHeat.ExceptionalStrictCost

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

namespace Setup
variable (h : Setup T r m a R)
include h

theorem double (hx : integerOn (lattice a) x) (hn : x ≠ 0)
    (hd : ∀ j, 0 ≤ mark a x j) :
    (∃ i, x = fundamental T r a i) ∨ 2 * least T r a R < energy R x := by
  obtain ⟨i,hi⟩ := h.base.active hx hn hd
  let y := fundamental T r a i
  by_cases e : x = y
  · exact .inl ⟨i,e⟩
  have hy : integerOn (lattice a) y := h.base.dual_int i
  have hw : integerOn (lattice a) (x-y) := by
    intro z hz
    obtain ⟨b,hb⟩ := hx _ hz
    obtain ⟨c,hc⟩ := hy _ hz
    exact ⟨b-c,by rw [inner_sub_left,hb,hc,Int.cast_sub]⟩
  have hm j : mark a y j = if j=i then 1 else 0 := h.base.dual_mark _ _
  have hu j : 0 ≤ mark a y j := by rw [hm];split <;> norm_num
  have hd' j : 0 ≤ mark a (x-y) j := by
    rw [mark,inner_sub_left,← mark,← mark,hm]
    split
    next ej => subst j; linarith
    exact sub_nonneg.mpr (hd _)
  have ha := h.simple_lower hw (sub_ne_zero.mpr e) hd'
  have hb := h.simple_lower hy (h.base.dual_nonzero _) hu
  obtain ⟨j,hj⟩ := h.base.active hw (sub_ne_zero.mpr e) hd'
  have hp : 0 < ⟪x-y,y⟫ := h.paired_pos hd' hj _
  right
  conv_rhs => rw [← sub_add_cancel x y,split_energy,norm_add_sq_real,h.additive hd' hu]
  rw [split_energy] at ha hb
  linarith

end Setup

end
end PolarHeat.Exceptional
