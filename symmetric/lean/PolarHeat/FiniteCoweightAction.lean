/-
The central action on a full curved factor has finite image as a set of transformations.
-/
import PolarHeat.CentralGap
import PolarHeat.FullCentralLattice
import PolarHeat.FullCorootIndex

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q (corootSpan Q) a S)
include d

theorem finite_image (hc : curved Q = ⊤) :
    (d.move '' (coweights Q : Set V)).Finite := by
  haveI := discrete_full hc (le_refl (coweights Q))
  have hp : CentralForm Q (coweights Q) :=
    ⟨d.central.toSimple,d.central.nonzero,included d.central,fun i z hz => by
      rw [real_inner_comm]; exact hz i⟩
  obtain ⟨τ,_,w,tr⟩ := coroot_transversal hp hc
  apply (Set.finite_range (fun i => d.move (w i))).subset
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hm⟩ := tr.complete _ hz
  exact ⟨i,funext fun x => ((d.free _ hz _ (tr.periods i) x).mpr hm).symm⟩

end CentralAction
end
end PolarHeat.Riemann
