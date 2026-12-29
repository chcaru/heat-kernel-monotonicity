/-
Deck maps act independently on product coordinates, and the action
in a coordinate depends only on the image of that component's pole.
-/
import PolarHeat.ProductSymmetry

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    {A X : Type*} [MetricSpace A] [MetricSpace X]


namespace MetricProduct

variable (P : MetricProduct A Y) (B : ∀ i, Symmetries (Y i)) (o : A)
    {f : A → X} (p : Covering f) (S : Symmetries A) (T : Symmetries X)

include P o in
lemma coordinate_joined (h : Joined A) (i : ι) : Joined (Y i) := by
  intro x y
  obtain ⟨g,hg,hg₀,hg₁⟩ := h (P.slice o i x) (P.slice o i y)
  exact ⟨fun t => P.e (g t) i,P.project hg i,by simp [hg₀],by simp [hg₁]⟩

include B in
lemma choose_middle (h : Joined A) (i : ι) (y : Y i) :
    ∃ m, (B i).flip m (P.e o i) = y := by
  obtain ⟨γ,hγ,h0,h1⟩ := P.coordinate_joined o h i (P.e o i) y
  exact ⟨γ (1/2),by rw [← h0,(B i).midpoint hγ,h1]⟩

include p S T B in
theorem separate (o : A) :
    ∃ move : ∀ i, Y i → Y i → Y i,
      ∀ D : A → A, Continuous D → (∀ x,f (D x) = f x) → ∀ x i,
        P.e (D x) i = move i (P.e (D o) i) (P.e x i) := by
  choose mid hm using P.choose_middle B o p.upstairs
  refine ⟨fun i z y => (B i).flip (mid i y) ((B i).flip (P.e o i) z),?_⟩
  intro D hc hd x i
  let m := P.e.symm fun j => mid j (P.e x j)
  have he : S.flip m o = x := by
    apply P.e.injective
    funext j
    unfold m
    rw [P.symmetry B p.upstairs,Equiv.apply_symm_apply,hm]
  have ht := p.orbit S T hc hd he
  rw [ht,P.symmetry B p.upstairs,P.symmetry B p.upstairs]
  rw [show P.e m = _ from P.e.apply_symm_apply _]

end MetricProduct
end
end PolarHeat
