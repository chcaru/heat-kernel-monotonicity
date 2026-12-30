/-
On the full coweight lattice the adjoint weight is the unique dominant minimizer.
-/
import PolarHeat.ExceptionalDouble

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

theorem root_weight (p : T.Prices j) : fundamental T r a j = axisVec r a T.θ := by
  have he : T.M j = T.δ • T.θ := funext fun i => p.root i
  simp only [fundamental,weight,weights,he,axisVec,combine,Pi.smul_apply,smul_eq_mul,
    Int.cast_mul,mul_smul,← Finset.smul_sum]
  rw [inv_smul_smul₀ (show (T.δ:ℝ) ≠ 0 by exact_mod_cast h.table.checked.δpos.ne')]

theorem dominant_full (p : T.Prices j) (e : T.Residues)
    (hx : integerOn (maximal T a) x) (hn : x ≠ 0)
    (hd : ∀ i,0 ≤ mark a x i)
    (he : energy R x ≤ energy R (fundamental T r a j)) :
    x = fundamental T r a j := by
  have hx' : integerOn (lattice a) x := fun z hz =>
    hx _ ((h.diag.maximal_form h.table).sub hz)
  rcases h.double hx' hn hd with ⟨i,rfl⟩|hl
  · have hi := (h.diag.allowed_iff h.table e).mp hx
    have hc := mul_le_mul_of_nonneg_left he h.diag.pos.le
    rw [h.price,h.price] at hc
    exact congrArg _ (p.unique h.table.checked h.mult hi hc)
  have hg : energy R (fundamental T r a j) < 2*least T r a R := by
    apply lt_of_mul_lt_mul_left _ h.diag.pos.le
    rw [least,mul_left_comm r 2, h.price,h.price]
    exact p.half h.table.checked h.mult
  exact False.elim ((hg.trans hl).not_ge he)

end Setup

end
end PolarHeat.Exceptional
