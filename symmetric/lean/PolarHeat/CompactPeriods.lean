/-
Adjoin all pure flat periods to the coroot group. Short representatives have only three possible values at each root.
-/
import PolarHeat.RootRestriction
import PolarHeat.FlatCompact
import PolarHeat.CosetSystem

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}


def compactPeriods (R : ι → Factor V) (L : Submodule ℤ V) :=
  corootSpan R ⊔ within L (curved R)ᗮ

omit [Fintype ι] in
theorem periods_compact (h : CentralForm R L) :
    Periods R L (compactPeriods R L) := by
  let q := h.periods
  refine ⟨q.nz,q.pos,q.distinct,q.integral,sup_le q.sub inf_le_left,
    fun i => Submodule.mem_sup_left (q.coroot i),sup_le q.cover ?_⟩
  intro z hz
  refine Submodule.subset_span ⟨hz.1,Or.inl ?_⟩
  intro i
  exact (Submodule.mem_orthogonal _ _).mp hz.2 _ (Submodule.subset_span ⟨i,rfl⟩)

omit [Fintype ι] in
lemma cell_labels (p : Periods R L Q) (hz : z ∈ L) (hx : InCell Q z) :
    CentralValues R z := by
  intro i
  obtain ⟨n,hn⟩ := p.integral _ hz i
  have hh := cell_iff.mp hx _ (Q.neg_mem (p.coroot i))
  have hu := cell_iff.mp hx _ (p.coroot i)
  rw [inner_neg_right,norm_neg] at hh
  rw [real_inner_smul_right,real_inner_comm (axis R i) z,norm_smul,Real.norm_of_nonneg two_pos.le,
    mul_pow,p.length,axis,real_inner_smul_left] at hh hu
  have hb : (-1:ℝ) ≤ ⟪(R i).a,z⟫ := by
    apply le_of_mul_le_mul_left _ (inv_pos.mpr (p.pos_sq i))
    linarith
  have ht : ⟪(R i).a,z⟫ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (inv_pos.mpr (p.pos_sq i))
    linarith
  rw [hn] at hb ht ⊢
  have hl : -1 ≤ n := by exact_mod_cast hb
  have hr : n ≤ 1 := by exact_mod_cast ht
  interval_cases n <;> norm_num

omit [InnerProductSpace ℝ V] in
lemma discrete_subgroup [DiscreteTopology L] (h : Q ≤ L) : DiscreteTopology Q :=
  DiscreteTopology.of_continuous_injective
    (f := fun z : Q => (⟨z.val,h z.property⟩ : L))
    (continuous_subtype_val.subtype_mk _) (fun _ _ he => Subtype.ext
      (congrArg (fun z : L => (z:V)) he))
end
end PolarHeat.Deck
