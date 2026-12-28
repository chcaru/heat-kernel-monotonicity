/-
Branch data for the normal Hessian on the two eigenspaces.
-/
import ClassicalGroups.WithinBlock

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}


structure Point (F : Family n) (S : Finset (Fin n)) (s r : ℝ) : Prop where
  small : Small S
  ne : r ≠ 0
  side : active (balanced S) s
  critical : F.Critical (atBlock S s r)
  inside : StrictOn F (atBlock S s r) S r
  outside : StrictOn F (atBlock S s r) Sᶜ (-r)
  radial : 0 < s * H F (atBlock S s r) (step S)
  signs : (s < 0 ∧ r < 0) ∨ (s < 0 ∧ 0 < r ∧ 2*S.card = n) ∨ (0 < s ∧ 0 < r)

theorem Law.point (L : Law F S) (h : Turning F) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → Point F S s (L.r s) := by
  obtain ⟨i,j,hc⟩ := L.small.cut
  have ha : Tendsto (fun s => (s,L.r s)) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_id.prodMk_nhds L.vanishes
  filter_upwards [L.critical,L.approaches.eventually (separated h),L.side,
    ha.eventually (radial_sign h hc L.small.2)] with s ht he hv hr
  intro hs
  obtain ⟨⟨hn,ho⟩,hz⟩ := ht hs
  have hp := hr hz hn
  change Model.sign (balanced S) (L.r s) (D (step S) (F.A i j) (atBlock S s (L.r s))) at hp
  refine ⟨L.small,hn,hs,hz,fun _ hi _ hj hij => he.inside L.small hz hn hi hj hij,?_,?_,?_⟩
  · intro a ha b hb hab
    rw [neg_mul]
    exact neg_pos.mpr (he.outside L.small hz hn (mem_compl.mp ha) (mem_compl.mp hb) hab)
  · rw [H,radial_value F hc hz hn,mul_left_comm]
    refine mul_pos (q_pos hc) ?_
    unfold Model.sign at hp
    split at hp
    next hh =>
      have : s < 0 := hs.resolve_right fun h => by simp [hh] at h
      exact mul_pos_of_neg_of_neg this hp
    next hh =>
      have hh := Bool.eq_false_iff.mpr hh
      rcases hs with hs|⟨_,hs⟩
      · exact mul_pos_of_neg_of_neg hs (mul_neg_of_neg_of_pos ((hv.1 hs).1 hh) hp)
      exact mul_pos hs (mul_pos (hv.2 hs hh) hp)
  rcases hs with hs|⟨hb,hs⟩
  · cases hb : balanced S
    · exact Or.inl ⟨hs,(hv.1 hs).1 hb⟩
    exact Or.inr (Or.inl ⟨hs,ho hb,of_decide_eq_true hb⟩)
  exact Or.inr (Or.inr ⟨hs,hv.2 hs hb⟩)
end
end HeatKernel.FirstFoot.Branches
