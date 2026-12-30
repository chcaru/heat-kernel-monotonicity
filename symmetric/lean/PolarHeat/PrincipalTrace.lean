/-
The leading coefficient and its full contracted quadratic moment on the axis.
-/
import PolarHeat.ProductDrift
import PolarHeat.WallQuadratic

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

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {ε r : ℝ} (A : ProductGerm R q) (B : WallGerm R q ε)
attribute [local instance] formNorm formSpace

namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

def leading (R : ι → Factor V) (G : ℝ → V → ℝ) (q : V) (ε : ℝ) :=
  constant R G q ε * (μ0 R q * factorScale R q ε)

include j in
lemma leading_pos (he : 0 < ε) (hl : ε < 1) (h : StarFlow R G) :
    0 < leading R G q ε :=
  mul_pos (constant_pos j he hl) (mul_pos (μ0_pos h q) (factorScale_pos ..))

omit [MeasurableSpace V] [BorelSpace V] in
include B in
lemma principal_axis (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    ∀ᶠ s in 𝓝 (0:ℝ), m.principal j (s,0) = factorScale R q ε * A.val (q+s • d) := by
  have ht : Tendsto (fun s : ℝ => (s,(0:V))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (m.principal_eq A B j he hl hk)] with s hs
  simpa [stretch,B.unit] using! hs

include B in
lemma zeroTerm_eq (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    m.zeroTerm j =ᶠ[𝓝 0] fun s => leading R G q ε * A.val (q+s • d) := by
  filter_upwards [m.principal_axis A B j he hl hk] with s hs
  rw [zeroTerm,hs,leading]
  ring

lemma principal_trace (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    trace2 R q (m.principal j) =ᶠ[𝓝 0] fun s =>
      let x := q+s • d
      factorScale R q ε * (((1-ε)⁻¹)^2 * quad R q A.val x + A.val x * quad R q B.val 0 -
      (1-ε)⁻¹/ε * (2 * μ0 R q * fderiv ℝ A.val x (wallVector R q))) := by
  apply (trace2_local R q (m.principal_eq A B j he hl hk)).trans
  exact Eventually.of_forall fun s => quad_weight B m.flow A.smooth (q+s • d) _ _
end LocalData
end
end PolarHeat.Stratum
