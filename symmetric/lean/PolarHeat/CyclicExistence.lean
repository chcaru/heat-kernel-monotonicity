/-
Exactly one intermediate lattice for each divisor of n.
-/
import PolarHeat.CyclicVertices

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}
namespace Frame
variable (h : Frame r e)
include h

theorem realize (hd : d ∣ n) :
    ∃! L : Submodule ℤ V, coroots e ≤ L ∧ L ≤ weights e ∧ index e L = d := by
  let i : Fin n := ⟨0,by have := h.rank;omega⟩
  let p := n / d
  let u := (p:ℤ) • e i
  let L := coroots e ⊔ Submodule.span ℤ {u}
  have lo : coroots e ≤ L := le_sup_left
  have hi : L ≤ weights e := by
    refine sup_le (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((weights e).smul_mem _ (weight e i))))
    rintro _ ⟨k,j,rfl⟩
    exact (weights e).sub_mem (weight e k) (weight e j)
  have hp : stride L (e i) = p := by
    apply Nat.dvd_antisymm
    · apply Int.natCast_dvd_natCast.mp
      exact stride_dvd.mpr ((show Submodule.span ℤ {u} ≤ L from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton _)))
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (step_mem L (e i))
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hh : (((stride L (e i):ℤ) - a*p) • e i) ∈ coroots e := by
      rw [sub_smul,mul_smul,← he,add_sub_cancel_right]
      exact hy
    have ht : (p:ℤ) ∣ n := Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd)
    exact Int.natCast_dvd_natCast.mp ((dvd_sub_left (dvd_mul_left _ _)).mp
      (ht.trans ((h.modulus _ i).mp hh)))
  have he : index e L = d := by
    rw [h.degree lo hi i,hp]
    exact Nat.div_div_self hd (by have := h.rank;omega)
  exact ⟨L,⟨lo,hi,he⟩,fun _ hy => h.unique_index hy.1 hy.2.1 lo hi (hy.2.2.trans he.symm)⟩

end Frame
end
end PolarHeat.TypeA
