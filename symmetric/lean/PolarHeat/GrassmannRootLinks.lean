/-
An explicit chain through the short roots connects all labels.
-/
import PolarHeat.GrassmannUnoriented
import PolarHeat.ConnectedBlock
import PolarHeat.SignedFullSpan

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

def singleRoot (i : Fin 3) : Root := Sum.inl (i,0)

lemma to_short {l : Root} {i : Fin 3} (h : ⟪root s l,axis s i⟫ ≠ 0) :
    Deck.linked (factors s) l (singleRoot i) := by
  apply Relation.EqvGen.rel
  change ⟪root s l,size⁻¹ • axis s i⟫ ≠ 0
  rw [real_inner_smul_right (F:=plane s)]
  exact mul_ne_zero (by unfold size; positivity) h

lemma connect_pair (s : ℕ) {a b : Fin 3} (h : a < b) :
    Deck.linked (factors s) (singleRoot a) (singleRoot b) := by
  let l : Root := Sum.inr (⟨(a,b),h⟩,true)
  have e : Deck.linked (factors s) l (singleRoot a) := by
    apply to_short
    simp only [l,root,long,if_true,inner_add_left,pair_short]
    simp [h.ne']
  refine e.rev.join (to_short ?_)
  simp only [l,root,long,if_true,inner_add_left,pair_short]
  simp [h.ne]

lemma link (s : ℕ) (l : Root) :
    Deck.linked (factors s) l (singleRoot (RotationGroup.first l)) := by
  apply to_short
  rw [pair_root,leading]
  exact one_ne_zero

theorem connected (hs : 0 < s) : Deck.RootConnected (factors s) := by
  refine ⟨⟨singleRoot 0⟩,(family hs).full_span (simple hs),fun i k => ?_⟩
  refine (link s i).join (Deck.linked.join ?_ (link s k).rev)
  rcases lt_trichotomy (RotationGroup.first i) (RotationGroup.first k) with h|h|h
  · exact connect_pair s h
  · rw [h]
    exact Deck.linked.refl ..
  exact (connect_pair s h).rev

end Flat

end
end PolarHeat.ThreePlane
