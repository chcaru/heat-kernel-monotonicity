/-
The two transport polynomials are given by the stated chord integrals, including their dependence on the face variable.
-/
import PolarHeat.CommonCoefficient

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

variable {ε : ℝ}
attribute [local instance] formNorm formSpace
namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

omit [MeasurableSpace V] [BorelSpace V] in
theorem first_integral (ε s : ℝ) :
    m.motion (ε,s) = ∫ r : ℝ in (0:ℝ)..1,
      m.a.potential (s • d + r • (center q d ε s - s • d)) := by
  simp [motion,Gauge.one,ride,chord,Geometry.moment,slice,liftV]

omit [MeasurableSpace V] [BorelSpace V] in
theorem second_integral (s : ℝ) (x : V) :
    m.a.two d (s,x) = ∫ r : ℝ in (0:ℝ)..1,
      r * m.a.op (m.a.one d) (s,s • d + r • (x - s • d)) := by
  simp [Gauge.two,ride,chord,Geometry.moment,slice]

end LocalData

end
end PolarHeat.Stratum
