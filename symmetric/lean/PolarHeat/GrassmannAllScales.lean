/-
Existence as irreducible symmetric Riemannian manifolds for every positive angular scale.
-/
import PolarHeat.HomotheticSpace
import PolarHeat.HomotheticSplit
import PolarHeat.GrassmannAngularSlope
import PolarHeat.GrassmannScaleModel
import PolarHeat.PaperClaims

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open Riemann MeasureTheory
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {Y Z : Type} [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)]

theorem any_scale (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (odd s) Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)) (P : Ordered s → Y),
      Symmetric (odd s) Y ∧ SimplyConnectedSpace Y ∧ Irreducible Y ∧ Framed r P ∧
      ForHeat (odd s) Y (fun K => {t | Good K t}.Finite ∧ FixedRise K) := by
  obtain ⟨Z,d,f,g,q,m,k,_,_,o⟩ := exists_oriented hs
  obtain ⟨Q,a,_⟩ := coordinates o
  obtain ⟨Y,d',f',g',e,u,b⟩ := Homothety.exists_space m
    (Real.sqrt_pos.mpr (div_pos a.positive hr))
  haveI := u.compact
  haveI := u.distance
  haveI : SimplyConnectedSpace Y := e.toHomotopyEquiv.simplyConnectedSpace_iff.mp k
  haveI := q.nontrivial_of_root m (connected hs).some
  have n : Nontrivial Y := e.injective.nontrivial
  have idc : LocalCover (id : Y → Y) :=
    ⟨Function.surjective_id,isLocalHomeomorph_iff_isCoveringMap.mp
      (Homeomorph.refl Y).isLocalHomeomorph,fun _ => ⟨1,one_pos,fun _ _ _ _ => rfl⟩⟩
  have i : Irreducible Y :=
    ⟨Y,d',u.compact,inferInstance,n,id,idc,segments (odd s),
      fun h => q.nonsplit m (connected hs) (Homothety.split b h)⟩
  have h := a.scaled hr b
  refine ⟨Y,d',f',g',_,u,inferInstance,i,h,?_⟩
  letI := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨G,w⟩ := occurs hs
  exact ⟨u.kernel.1,fun μ K p => (w.angular h (u.canonical p)).2⟩

end Flat

end
end PolarHeat.ThreePlane
