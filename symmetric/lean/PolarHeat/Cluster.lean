/-
Coordinate projection onto any collection of rank-one components.
-/
import PolarHeat.IsolatedRoots

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι]

def cluster (R : ι → Factor V) (s : Finset ι) (z : V) := ∑ i ∈ s, part R z i

variable {s : Finset ι}

lemma cluster_add (R : ι → Factor V) (s : Finset ι) (x y : V) :
    cluster R s (x+y) = cluster R s x + cluster R s y := by
  simp only [cluster,part_add,sum_add_distrib]

lemma cluster_smul (R : ι → Factor V) (s : Finset ι) (b : ℝ) (z : V) :
    cluster R s (b • z) = b • cluster R s z := by
  simp only [cluster,part,real_inner_smul_right,smul_sum,smul_smul]

lemma Periods.project_one (p : Periods R L Q) (hi : isolated R i)
    (h : single R z) (ht : touched R z i) (hs : i ∈ s) : cluster R s z = z := by
  rw [cluster,sum_eq_single_of_mem i hs, p.restore hi h ht]
  intro j _ hj
  have he : ⟪(R j).a,z⟫ = 0 := by
    conv_lhs => rhs; rw [← p.restore hi h ht]
    rw [part,real_inner_smul_right,axis_orth hi hj,mul_zero]
  rw [part,he,zero_smul]

lemma Periods.project_single (p : Periods R L Q) (hs : ∀ i ∈ s, isolated R i)
    (h : single R z) : cluster R s z = z ∨ cluster R s z = 0 := by
  by_cases ht : ∃ i ∈ s, touched R z i
  · obtain ⟨i,hi,hz⟩ := ht
    exact Or.inl (p.project_one (hs i hi) h hz hi)
  exact Or.inr (sum_eq_zero fun i hi => part_zero (fun e => ht ⟨i,hi,e⟩))

lemma Periods.project_axis (p : Periods R L Q) (hi : isolated R i)
    (he : z = axis R i ∨ z = -axis R i) :
    (i ∈ s → cluster R s z = z) ∧ (i ∉ s → cluster R s z = 0) := by
  have hi' : single R z := by
    have ha : axis R i ∈ block R i := (block R i).smul_mem _ (linked.refl R i).mem
    refine Or.inr ⟨i,?_⟩
    rcases he with rfl|rfl
    · exact ha
    exact Submodule.neg_mem _ ha
  have ht : touched R z i := by
    rcases he with rfl|rfl <;> simp [touched,p.eval]
  refine ⟨p.project_one hi hi' ht,fun hn => sum_eq_zero ?_⟩
  intro j hj
  have hj' : j ≠ i := fun e => hn (e ▸ hj)
  rcases he with rfl|rfl <;> simp [part,axis_orth hi hj']
end
end PolarHeat.Deck
