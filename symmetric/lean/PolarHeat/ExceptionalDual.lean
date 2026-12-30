/-
Identify the full coweight lattice of the actual root family and the integral columns of its dual.
-/
import PolarHeat.ExceptionalForms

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

namespace Diagram
variable (h : Diagram r a) (c : Certified T)
include h c

theorem allowed_iff (e : T.Residues) :
    integerOn (maximal T a) (fundamental T r a i) ↔ T.allowed i := by
  constructor
  · intro hv
    obtain ⟨k,hk⟩ := hv _ (weight_mem _ _ T.first)
    rw [h.pair c,div_eq_iff (show (T.δ:ℝ) ≠ 0 by exact_mod_cast c.checked.δpos.ne'),mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk⟩
  intro hv x hx
  refine TypeA.integral_span ?_ hx
  rintro _ ⟨j,rfl⟩
  obtain ⟨b,hb⟩ := (Table.allowed_iff e i).mp hv j
  exact ⟨b,by rw [h.pair c,hb,Int.cast_mul,mul_div_cancel_left₀ _
    (show (T.δ:ℝ) ≠ 0 by exact_mod_cast c.checked.δpos.ne')]⟩

omit [Fintype ι] in
theorem coweights (u : Restricted r m a R) : Alcove.coweights R = maximal T a := by
  have f := h.frame c.checked c.orbits
  apply le_antisymm
  · intro x hx
    rw [f.maximal_iff]
    intro i
    exact h.on_simple u (test_upper (Alcove.coweights R))
      (fun j z hz => by rw [real_inner_comm];exact hz j) i _ hx
  intro x hx i
  obtain ⟨l,_,hl⟩ := u.left c.orbits h.pos i
  have he : integerOn (maximal T a) (axisVec r a l) := by
    intro y hy
    refine TypeA.integral_span ?_ hy
    rintro _ ⟨j,rfl⟩
    exact ⟨l j,by rw [axisVec,rescale,real_inner_smul_left,f.combination,
      mul_comm (l j:ℝ),inv_mul_cancel_left₀ h.pos.ne']⟩
  rw [real_inner_comm]
  rcases hl with hi | hi
  · rw [hi]; exact he x hx
  obtain ⟨b,hb⟩ := he x hx
  exact ⟨-b,by rw [hi,inner_neg_left,hb,Int.cast_neg]⟩

end Diagram

end
end PolarHeat.Exceptional
