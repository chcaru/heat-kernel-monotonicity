/-
Each root moves a weight and gives two nonvanishing compact generators.
-/
import PolarHeat.SevenToralMetric

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma generators_ne (g : Diagram 1 a) (hx : x ∈ roots a) :
    P a x ≠ 0 ∧ Q a x ≠ 0 := by
  obtain ⟨y,hy,h⟩ := has_edge g hx
  let i : Node a := ⟨y+x,(node_add g hx hy).mpr h⟩
  let j : Node a := ⟨y,hy⟩
  have he : jump a (-x) i j = 0 := by
    rw [jump_entry,if_neg]
    intro k
    have hz : x = -x := add_left_cancel (show y+x = y+-x from k)
    have ha := congrArg (fun t => ⟪t,y⟫) hz
    rw [inner_neg_left,h] at ha
    norm_num at ha
  have hn := jump_ne i j (x := x) rfl
  constructor
  · intro e
    apply hn
    simpa [P,re,he] using congrArg (fun Z : M a => Z (.inl i) (.inl j)) e
  intro e
  apply hn
  simpa [Q,im,he] using congrArg (fun Z : M a => Z (.inr i) (.inl j)) e

lemma generators_orthogonal (g : Diagram 1 a) (hx : x ∈ roots a) :
    ⟪P a x,Q a x⟫ = 0 := by
  have h := action_skew (ι := Index a) ⟨_,H_skew a x⟩ (P a x) (P a x)
  change ⟪⁅H a x,P a x⁆,P a x⟫ = -⟪P a x,⁅H a x,P a x⁆⟫ at h
  rw [H_P,real_inner_self_eq_norm_sq,root_size g hx,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (P a x)] at h
  linarith

end
end PolarHeat.Seven
