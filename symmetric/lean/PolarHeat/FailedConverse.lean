/-
A family of mixed symmetric spaces with strictly decreasing maximal flats and finite ambient exceptions.
-/
import PolarHeat.TriangularPair
import PolarHeat.AllMaximalFlats
import PolarHeat.RoundRestricted
import PolarHeat.IntrinsicCartanOrder
import PolarHeat.SphereRepresentatives

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Frames PDE Deck
open Riemann MeasureTheory Bundle Manifold
open scoped Manifold

/-- A genuine compact symmetric geometry in which all maximal flats have strict order
and the ambient heat kernel has only finitely many good times. -/
def FailedConverse (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℝ B)
    (_ : FiniteDimensional ℝ B) (_ : ChartedSpace B Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,B) y)),
      Riemann.Symmetric B Y ∧ AllFlats Y ∧
      ForHeat B Y (fun K => {t | Good K t}.Finite) ∧
      (∃ K, Canonical (X := Y) K) ∧ ∀ K, Canonical (X := Y) K → {t | Good K t}.Finite

theorem Projection.converse [FiniteDimensional ℝ E]
    (h : Projection 1 (√3) p) (hd : 3 ≤ finrank ℝ E) : FailedConverse X := by
  obtain ⟨a⟩ := unit_exists (by omega : 0 < finrank ℝ E)
  haveI : Nonempty X := ⟨p (a,a)⟩
  let G := EuclideanSpace ℝ (Fin (finrank ℝ E - 1))
  have hg : 2 ≤ finrank ℝ G := by simp [G]; omega
  haveI : Nonempty (UnitVec G) := unit_exists (by omega : 0 < finrank ℝ G)
  let u := Classical.arbitrary (UnitVec G)
  obtain ⟨s⟩ := planes E
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have z := s.realized h
  let q := s.restricted h u (a,a) hg
  have he : (1:ℝ) ≠ √3 := by
    intro he
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    rw [← he] at hs
    norm_num at hs
  have hn := RoundRoot.unequal u h.pos h.right he
  obtain ⟨μ,K,k⟩ := z.kernel.1
  refine ⟨Two G,_,_,_,_,_,z,q.flat_order z (RoundRoot.triangular u),
    ⟨z.kernel.1,fun _ _ k => q.coupled z k hn⟩,⟨K,z.canonical k⟩,?_⟩
  intro L hl
  obtain ⟨ν,l⟩ := (z.canonical_iff L).mp hl
  exact q.coupled z l hn

end
end PolarHeat.Round
