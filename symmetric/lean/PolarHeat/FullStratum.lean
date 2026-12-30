/-
The full singular expansion and its mixed derivative formula from the radial equation and interior analysis.
-/
import PolarHeat.FaceDerivativeLimit

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

/-- Both assertions of Lemma 11.1, allowing either orientation of a root
and allowing nonreduced systems. No regularity of the correction at the
endpoint, nor any transversality between the incident walls, is assumed. -/
theorem formula (h : StarFlow R G) (e : Line R q d) : Formula R G q d := by
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  obtain ⟨m⟩ := localize h e
  obtain ⟨A⟩ := product_germ R q
  obtain ⟨ε,_,B,k,hk,_⟩ := (m.coefficients A).exists
  obtain ⟨c,hc,he⟩ := hk.remove
  exact ⟨c,m.coefficient A B,hc,he,hk.derivative⟩
end
end PolarHeat.Stratum
