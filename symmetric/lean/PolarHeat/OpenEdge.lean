/-
The contact average gives the foot inequality at both sides of an edge, without choosing barycentric coefficients or fixing the set of ties.
-/
import PolarHeat.ContactMean

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}


def Edge (Q : Submodule ℤ V) (q d : V) := ∀ᶠ t in 𝓝 (0:ℝ), InCell Q (q+t • d)

lemma Edge.cell (h : Edge Q q d) : InCell Q q := by simpa using h.self_of_nhds

lemma Edge.orthogonal (h : Edge Q q d) (hz : Nearest Q q z) : ⟪d,z⟫ = 0 := by
  have hc := (h.cell.nearest_iff hz.1).mp hz
  have ht : ∀ᶠ t in 𝓝 (0:ℝ),t*⟪d,z⟫ ≤ 0 := by
    filter_upwards [h] with t he
    have hh := cell_iff.mp he _ hz.1
    rw [inner_add_left,real_inner_smul_left] at hh
    linarith
  exact foot_zero continuousAt_const ht

lemma Edge.keep (h : Edge Q q d) {t : ℝ} (ht : InCell Q (q+t • d))
    (hz : Nearest Q q z) : Nearest Q (q+t • d) z := by
  rw [ht.nearest_iff hz.1,inner_add_left,real_inner_smul_left,h.orthogonal hz,mul_zero,add_zero]
  exact (h.cell.nearest_iff hz.1).mp hz

variable [FiniteDimensional ℝ V] [DiscreteTopology Q]

lemma Edge.normal (h : Edge Q q d) (hd : ⟪d,q⟫ = 0) :
    ⟪d,total Q q⟫ = 0 := by
  rw [total,inner_sum]
  exact sum_eq_zero fun _ hz => by rw [inner_sub_right,hd,h.orthogonal (mem_contacts.mp hz),sub_zero]

lemma Edge.foot (h : Edge Q q d) (hz : total Q q = 0) : Foot Q q d := by
  filter_upwards [h] with s hs F hf
  have hn : 0 < ((contacts Q q).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_contacts.mpr h.cell⟩)
  have he : ∑ z ∈ contacts Q q, F (q-z) = 0 := by
    rw [← map_sum];change F (total Q q) = 0;rw [hz,map_zero]
  have hu : ∑ z ∈ contacts Q q, (F (q-z)+s*F d) ≤ 0 := by
    refine sum_nonpos fun z hzz => ?_
    have hh := hf _ (h.keep hs (mem_contacts.mp hzz))
    rw [show q+s • d-z=q-z+s • d by abel,map_add,map_smul,smul_eq_mul] at hh
    exact hh
  rw [sum_add_distrib,he,zero_add,sum_const,nsmul_eq_mul] at hu
  exact nonpos_of_mul_nonpos_right hu hn
end
end PolarHeat.Exceptional
