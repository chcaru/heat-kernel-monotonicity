/-
Discreteness and full real span follow from the simplex coordinates and lattice inclusions.
-/
import PolarHeat.CyclicOrigin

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

theorem discrete (hi : L ≤ weights e) : DiscreteTopology L := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro a
  let B (i j : Fin n) := {b : L | |⟪root r e i j,(b:V)-a⟫| < 1}
  suffices ({a} : Set L) = ⋂ i, ⋂ j, B i j by
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop : Continuous fun b : L => |⟪root r e i j,(b:V)-a⟫|) continuous_const
  ext b
  simp only [Set.mem_singleton_iff,Set.mem_iInter,B,Set.mem_setOf_eq]
  refine ⟨by rintro rfl;simp,fun hb => ?_⟩
  have hz (i j) : atIndex r e ((b:V)-a) i = atIndex r e ((b:V)-a) j := by
    obtain ⟨l,hl⟩ := h.p_int (hi (L.sub_mem b.property a.property)) i j
    have hc := hb i j
    rw [hl,← Int.cast_abs] at hc
    have ht : |l| < 1 := by exact_mod_cast hc
    rw [show l = 0 by rw [abs_lt] at ht;omega,Int.cast_zero,diff] at hl
    exact sub_eq_zero.mp hl
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h.vanishes
  intro i
  have ht := (sum_congr (s₁ := univ) rfl (fun j _ => hz j i))
  rw [h.coord_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left h.size.ne'

lemma full (lo : coroots e ≤ L) [DiscreteTopology L] : IsZLattice ℝ L := by
  constructor
  apply top_unique
  rw [← h.spans,space,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have he := lo ((h.modulus (n:ℤ) i).mpr dvd_rfl)
  have ht := Submodule.subset_span (R := ℝ) (s := (L : Set V)) he
  rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast] at ht
  exact (Submodule.smul_mem_iff _ h.size.ne').mp ht

end Frame
end
end PolarHeat.TypeA
