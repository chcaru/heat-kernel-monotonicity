/-
The given metric factor is isometric to its exponential leaf, including at the cut locus.
-/
import PolarHeat.RectangleLeaf

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ} [FiniteDimensional ℝ T]

variable [CompactSpace X] (S : Symmetries X)
include S

theorem leaf_iso :
    Nonempty (A ≃ᵢ q.piece (p.directions d)) := by
  let D := p.directions d
  let f : q.piece D → A := fun x => (p.e x).1
  have hb (x : q.piece D) : (p.e x).2 = (p.e q.o).2 := by
    rw [← q.lift_eq x]
    exact p.horizontal_exp d (q.lift_mem x)
  have hf : Isometry f := Isometry.of_dist_eq (fun x y =>
    (p.horizontal _ _).mp ((hb y).trans (hb x).symm))
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨u,he,_⟩ := q.shortest (p.e.symm (a,(p.e q.o).2))
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show u ∈ D ⊔ Dᗮ from by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial)
    have h := p.coordinates d S hv hw
    rw [he,p.e.apply_symm_apply] at h
    exact ⟨q.coord hv,congrArg Prod.fst h.symm⟩
  let g : q.piece D ≃ᵢ A := ⟨Equiv.ofBijective f ⟨hf.injective,hs⟩,hf⟩
  exact ⟨g.symm⟩
end Rectangle
end
end PolarHeat
