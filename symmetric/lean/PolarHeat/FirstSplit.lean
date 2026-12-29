/-
The shortest vectors generate an integral orthogonal summand.
No rank or normalization assumption is made on the lattice.
-/
import PolarHeat.OrthogonalSplit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L : Submodule ℤ V} {r : ℝ}

omit [InnerProductSpace ℝ V] in
lemma roots_span_le : Submodule.span ℤ (Roots L r) ≤ L :=
  Submodule.span_le.mpr fun _ hv => hv.1

omit [InnerProductSpace ℝ V] in
lemma Minimum.restrict (h : Minimum L r) :
    Minimum (Submodule.span ℤ (Roots L r)) r := by
  obtain ⟨v, hv⟩ := h.attained
  exact ⟨h.pos, ⟨v, Submodule.subset_span hv, hv.2⟩, fun z hz => h.lower z (roots_span_le hz)⟩

/-- The minimum outside a proposed integral direct sum would make
a non-equilateral strictly acute contact. -/
theorem Minimum.split [FiniteDimensional ℝ V] [DiscreteTopology L] (h : Minimum L r)
    (T : TriangleLaw L) :
    Split L (Submodule.span ℤ (Roots L r)) (orthPeriods L (Submodule.span ℤ (Roots L r))) := by
  let R := Submodule.span ℤ (Roots L r)
  let H := R ⊔ orthPeriods L R
  apply (split_iff roots_span_le).mpr
  change L ≤ H
  by_contra he
  obtain ⟨w, hw, hwH, hmin⟩ := shortest_complement he
  have hin {z} (hz : z ∈ Roots L r) : z ∈ H :=
    (le_sup_left : R ≤ H) (Submodule.subset_span hz)
  have hw0 : w ≠ 0 := fun e => hwH (e ▸ H.zero_mem)
  have hlen : 2 * r < ‖w‖ ^ 2 :=
    lt_of_le_of_ne (h.lower w hw hw0) fun e => hwH (hin ⟨hw, e.symm⟩)
  have hvw : ∃ v ∈ Roots L r, 0 < ⟪v, w⟫ := by
    by_contra! hno
    have heq : ∀ v ∈ Roots L r, ⟪v, w⟫ = 0 := by
      intro v hv
      have hh := hno _ (roots_neg hv)
      rw [inner_neg_left] at hh
      exact le_antisymm (hno _ hv) (neg_nonpos.mp hh)
    exact hwH ((le_sup_right : orthPeriods L R ≤ H) ⟨hw, fun _ hv => span_ortho heq hv⟩)
  obtain ⟨v, hv, hc⟩ := hvw
  have hvH := hin hv
  have hcv := min_inner_bound (hmin _ (L.sub_mem hw hv.1) (sub_outside hwH hvH))
  rw [real_inner_comm v w] at hcv
  obtain ⟨q, hq⟩ := exists_triple hv.1 hw (h.ne hv) (by rw [hv.2]; exact hlen.le) hc hcv
    (fun z hz _ hvz hwz => by
      by_cases e : z ∈ H
      · exact .inl ⟨by rw [hv.2]; exact h.lower _ (L.sub_mem hv.1 hz) (sub_ne_zero.mpr hvz.symm),
          hmin _ (L.sub_mem hw hz) (sub_outside hwH e)⟩
      · exact .inr ⟨hmin z hz e, hmin _ (L.sub_mem hv.1 hz) (sub_from_outside hvH e),
          by rw [hv.2]; exact h.lower _ (L.sub_mem hw hz) (sub_ne_zero.mpr hwz.symm)⟩)
  exact hlen.ne ((T hq).2.trans hv.2).symm
end
end PolarHeat
