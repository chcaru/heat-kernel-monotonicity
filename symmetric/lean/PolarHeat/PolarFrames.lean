/-
Compact frames covering a projection with stabilizer adjustments for two frames at the same point.
-/
import PolarHeat.StabilizerGraphs
import PolarHeat.PolarCoverModel

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M} in
theorem Isotropy.conjugate_point {G : M.Isotropy} {x y : H} (hu : U ∈ G.carrier)
    (hv : V ∈ (G.atPoint x).carrier) (hy : U x = y) :
    U * V * star U ∈ (G.atPoint y).carrier := by
  subst y
  let f := fun Z => U * Z * star U
  have hh : IsPreconnected (f '' (G.atPoint x).carrier) :=
    (G.fixing x).conn.image f (by unfold f; fun_prop)
  refine hh.subset_connectedComponentIn
    ⟨1,(G.atPoint x).one,by simp [f,G.right hu]⟩ ?_ ⟨V,hv,rfl⟩
  rintro _ ⟨A,ha,rfl⟩
  obtain ⟨ha,he⟩ := G.point ha
  refine ⟨G.mul (G.mul hu ha) (G.inv hu),?_⟩
  unfold f
  rw [mul_apply_eq_comp,← mul_apply_eq_comp (star U) U,G.left hu]
  change (U*A) x = _
  rw [mul_apply_eq_comp,he]

/-- Polar parameters with an orthogonal frame and a compact stabilizer
of each image point. Two frames of the same point can be compared within N. -/
structure Frames (E X : Type) [TopologicalSpace E] [TopologicalSpace X] where
  proj : E → X
  cont : Continuous proj
  g : E → H →L[ℝ] H
  continuous : Continuous g
  mem : ∀ a, g a ∈ M.K
  stab : X → M.Isotropy
  N : M.Isotropy
  graph : IsCompact {z : (E × E) × (H →L[ℝ] H) | z.2 ∈ (stab (proj z.1.1)).carrier}
  compare : ∀ a b, proj a = proj b →
    ∃ W ∈ (stab (proj a)).carrier, star (g a) * W * g b ∈ N.carrier
end SymmetricPair
end
end PolarHeat
