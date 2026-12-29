/-
Derive the global antipodal action from period angles at a single pole.
-/
import PolarHeat.FlatLabel
import PolarHeat.ParityCos
import PolarHeat.RoundArc

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type} [MetricSpace X] {U : Type} [MetricSpace U]
    {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {s t : Piece R L}

namespace Presentation
variable (p : Presentation X U R L Y) (d : Decomposition R L)


open Round Module

structure RoundLabel (s : Piece R L) (i j : ι) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dimension : (finrank ℝ E : ℝ) = (R i).m+2
  radius : ℝ
  length : radius * π = ‖axis R i‖
  e : Y s ≃ Pair E
  metric : ∀ a b, dist a b ^ 2 = Round.cost radius (e a) (e b)
  pole : ∀ z ∈ within L s.val,
    let u := e (p.origin s)
    let v := e (p.P.e (p.shift z p.pole) s)
    ⟪u.1.val,v.1.val⟫ = cos (⟪(R i).a,z⟫*π) ∧
    ⟪u.2.val,v.2.val⟫ = cos (⟪(R j).a,z⟫*π)

namespace RoundLabel
attribute [local instance] normed inner finite
variable {p} (a : p.RoundLabel s i j) (h : Lock R L i j)
    (q : Periods R L Q) (w : within L s.val = diagonal R i j)

include q in
lemma positive : 0 < a.radius := by
  have hl := q.length i
  have hu := inv_pos.mpr (q.pos_sq i)
  rw [← hl] at hu
  exact pos_of_mul_pos_left (a.length.symm ▸ (norm_pos_iff.mpr
    (fun he => by simp [he] at hu))) pi_pos.le

lemma displacement (hz : z ∈ within L s.val) (b : Y s) :
    dist b (p.act s z b) ^ 2 =
      (a.radius * arccos (cos (⟪(R i).a,z⟫*π))) ^ 2 +
      (a.radius * arccos (cos (⟪(R j).a,z⟫*π))) ^ 2 := by
  obtain ⟨hu,hv⟩ := a.pole z hz
  rw [p.displacement hz.1 s (p.origin s),a.metric,show p.act s z (p.origin s) =
    p.P.e (p.shift z p.pole) s from (p.coordinate hz.1 _ _).symm,
    Round.cost,arc,arc,hu,hv]

include h q w in
lemma action (hz : z ∈ within L s.val) (b : Y s) :
    a.e (p.act s z b) = a.e b ∨ a.e (p.act s z b) = anti (a.e b) := by
  have hd := a.displacement hz b
  obtain ⟨he,hv⟩ := h.signs q (w ▸ hz)
  rw [← he] at hd
  rcases hv with hv|hv
  · simp [hv] at hd
    exact Or.inl (congrArg a.e hd.symm)
  right
  rw [a.metric,hv,arccos_neg_one,← two_mul] at hd
  exact joint_farthest (a.positive q) hd


include h q w in
lemma flip (b : Y s) :
    a.e (p.act s (axis R i + axis R j) b) = anti (a.e b) := by
  have hm : axis R i + axis R j ∈ within L s.val := by
    rw [w]; exact Submodule.subset_span (Set.mem_insert ..)
  have hd := a.displacement hm b
  rw [a.metric,inner_add_right,inner_add_right,q.eval,q.eval,axis_orth h.right h.ne,
    axis_orth h.left h.ne.symm,add_zero,zero_add,one_mul,cos_pi,arccos_neg_one,← two_mul] at hd
  exact joint_farthest (a.positive q) hd

end RoundLabel


end Presentation
end
end PolarHeat.Deck
