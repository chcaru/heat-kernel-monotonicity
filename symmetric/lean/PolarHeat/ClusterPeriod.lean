/-
Projection of the period lattice to an entire sphere class, without any choice of basis.
-/
import PolarHeat.Cluster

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

variable {s : Finset ι}

lemma Periods.project_generator (p : Periods R L Q)
    (hs : ∀ i ∈ s, isolated R i)
    (hc : ∀ i j, Match R i j → axis R i + axis R j ∈ L → (i ∈ s ↔ j ∈ s))
    (hz : z ∈ L) (h : valid R z) : cluster R s z = z ∨ cluster R s z = 0 := by
  rcases h with h|⟨i,j,m,u,v,hu,hv,rfl⟩
  · exact p.project_single hs h
  have hd (i : ι) (w : V) (hw : w = axis R i ∨ w = -axis R i) :
      axis R i - w ∈ L := by
    rcases hw with rfl|rfl
    · simp
    simpa only [sub_neg_eq_add,two_smul] using p.sub (p.coroot i)
  have he : axis R i + axis R j ∈ L := by
    have hh := L.add_mem (L.add_mem (hd i u hu) (hd j v hv)) hz
    convert! hh using 1
    abel
  have ho := hc i j m he
  rw [cluster_add]
  by_cases hi : i ∈ s
  · exact Or.inl (by rw [(p.project_axis m.left hu).1 hi,(p.project_axis m.right hv).1 (ho.mp hi)])
  exact Or.inr (by rw [(p.project_axis m.left hu).2 hi,
    (p.project_axis m.right hv).2 (mt ho.mpr hi),add_zero])

theorem Periods.project (p : Periods R L Q) (hL : L = allowed R L)
    (hs : ∀ i ∈ s, isolated R i)
    (hc : ∀ i j, Match R i j → axis R i + axis R j ∈ L → (i ∈ s ↔ j ∈ s))
    (hz : z ∈ L) : cluster R s z ∈ L := by
  rw [hL] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases p.project_generator hs hc hx.1 hx.2 with e|e
    · exact e.symm ▸ hx.1
    rw [e]; exact L.zero_mem
  | zero => simp [cluster,part]
  | add _ _ _ _ ha hb => rw [cluster_add]; exact L.add_mem ha hb
  | smul k z _ ha =>
    rw [← Int.cast_smul_eq_zsmul ℝ,cluster_smul,Int.cast_smul_eq_zsmul]
    exact L.smul_mem k ha
end
end PolarHeat.Deck
