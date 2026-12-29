/-
A perpendicular foot works on every edge passing the explicit root and Gram tests. All nearest periods are retained.
-/
import PolarHeat.TwoWeights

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


lemma Frame.zero_label (h : Frame r a w) (hk : k ≠ e.i) (hk' : k ≠ e.j) :
    ⟪a k,e.point w⟫ = 0 := by
  simp [Position.point,real_inner_smul_right,inner_add_right,h.pair,hk,hk']

lemma Frame.full_label (h : Frame r a w) (hv : e.Valid)
    (hi : l e.i = e.c) (hj : l e.j = e.b) :
    ⟪combine a l,e.point w⟫ = r := by
  have he : e.height l = e.N := by
    rw [Position.height,hi,hj,mul_comm e.u,mul_comm e.v,hv.face]
  rw [h.row_point,he,mul_div_cancel_right₀ _ hv.number.ne']

theorem Frame.foot [FiniteDimensional ℝ V] [DiscreteTopology Q]
    (h : Frame r a w) (p : Central r a L Q) (hs : Roots r a B Q)
    (hv : e.Valid) (hb : ∀ l ∈ B, e.bounded l)
    (hl : l ∈ B) (hi : l e.i = e.c) (hj : l e.j = e.b)
    (hd : ⟪e.direction w,e.point w⟫ = 0) :
    Foot Q (e.point w) (e.direction w) := by
  have hc := h.edge hs hv hb
  apply hc.foot
  refine h.edge_span hv hi hj ?_ ?_ (hc.normal hd)
  · intro k hk hk'
    apply total_normal h.pos (h.norm _) (p.axis _)
    intro z hz
    obtain ⟨b,hb'⟩ := p.integer z (p.sub hz) k
    refine ⟨-b,?_⟩
    rw [inner_sub_right,h.zero_label hk hk',h.value,hb',Int.cast_neg]
    ring
  have hm : combine a l ∈ Q := by
    rw [hs.coroots]
    exact Submodule.subset_span ⟨l,hl,.inl rfl⟩
  apply total_normal h.pos (hs.size _ hl) hm
  intro z hz
  obtain ⟨b,hb'⟩ := h.integral p l hz
  refine ⟨1-b,?_⟩
  rw [inner_sub_right,h.full_label hv hi hj,hb',Int.cast_sub,Int.cast_one]
  ring
end
end PolarHeat.Exceptional
