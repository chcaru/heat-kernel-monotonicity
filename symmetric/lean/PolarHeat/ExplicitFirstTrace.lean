/-
The normalized coefficient of the actual heat expansion is the stated trace and chord integral for every sufficiently small contraction.
-/
import PolarHeat.FaceCoefficientUnique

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

theorem trace_formula {b : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (e : Expansion (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) (fun _ => 1) b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ),
      let x := (1-ε) • (q+s • d)
      0 < BF R q x ∧ b s =
      (1-ε) * Riemann.correction R G x +
      ε * (∫ r : ℝ in (0:ℝ)..1, m.a.potential (s • d + r • (x-q - s • d))) +
      ε*(1-ε)*traceBF R q x / BF R q x := by
  obtain ⟨A⟩ := product_germ R q
  obtain ⟨ε,_,B,k,hk,-⟩ := (m.coefficients A).exists
  obtain ⟨c',hc',he⟩ := hk.remove
  have hb := (unique_expansion hc hc' e he).2
  filter_upwards [hk.trace_formula] with ε hh
  filter_upwards [hh,hb] with s hs hu
  dsimp only
  rw [hu,hs.2,m.first_integral]
  simpa only [and_true,center,site,spot,add_zero] using hs.1

end LocalData

end
end PolarHeat.Stratum
