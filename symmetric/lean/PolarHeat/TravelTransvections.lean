/-
In the orthogonal realization, every radial translation is the product of two point symmetries.
-/
import PolarHeat.ConnectedTransvections
import PolarHeat.RealizedMetricRoots
import PolarHeat.IsometryAction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem travel_reflect (v : T) :
    M.S * M.travel v = star (M.travel v) * M.S := by
  have hk : M.S ∈ M.K := ⟨M.symmetry,M.fix⟩
  have he : M.action M.S v = -v := by
    apply M.inj
    rw [M.P_action hk,M.anti,neg_mul,mul_assoc,(M.unitary M.symmetry).1,mul_one,map_neg]
  rw [M.travel_action hk,he,M.travel_neg]

theorem travel_two (v : T) :
    M.travel (v+v) = M.travel v * M.S * star (M.travel v) * M.S := by
  rw [M.travel_add (Commute.refl _),mul_assoc (M.travel v) M.S,← M.travel_neg,
    M.travel_reflect,M.travel_neg,star_star,mul_assoc,mul_assoc,M.involution,mul_one]
end SymmetricPair
end
end PolarHeat

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open SymmetricPair Set
variable {Z : Type} {f : X → Z}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem moves_by_transvection (U : H →L[ℝ] H) (hu : U ∈ h.group)
    (hv : h.move U ∈ transvections R.s) (V : H →L[ℝ] H) (hw : V ∈ h.group)
    (hz : h.move V ∈ transvections R.s) : h.move (U * V) ∈ transvections R.s := by
  have he : h.move (U * V) = h.move U * h.move V :=
    IsometryEquiv.ext (h.move_mul hu hw)
  rw [he]
  exact (transvections R.s).mul_mem hv hz

theorem travel_transvection : h.move ((R.pair h x).travel v) ∈ transvections R.s := by
  let M := R.pair h x
  let a := (2:ℝ)⁻¹ • v
  let U := M.travel a
  have hu : U ∈ h.group := M.travel_mem _
  have he : U * M.S * star U = R.S h (h.move U x) := by
    have hj := R.S_natural h (h.move U) x
    rw [h.rep_move hu] at hj
    change U * R.S h x * star U = _
    rw [hj,mul_assoc,(M.unitary hu).1,mul_one]
  have hw : M.travel v = h.rep (R.s (h.move U x) * R.s x) := by
    have ha : a+a = v := by rw [← two_smul ℝ];exact smul_inv_smul₀ (by norm_num) v
    rw [← ha,M.travel_two,he]
    exact h.mul _ _
  apply Subgroup.subset_closure
  refine ⟨h.move U x,x,?_⟩
  change h.move (M.travel v) = _
  rw [hw,h.move_rep]
end Reflections

end
end PolarHeat.Riemann
