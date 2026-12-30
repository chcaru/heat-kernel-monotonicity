/-
Uniqueness as a full germ at the face and the Gaussian trace formula for that same germ for every small contraction.
-/
import PolarHeat.CoefficientBalance
import PolarHeat.SmoothStratum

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

variable {A : ProductGerm R q} {b b' : ℝ → ℝ} {k k' : ℝ}

theorem HasCoefficient.common {m : LocalData R G q d} (h : m.HasCoefficient A k b)
    (h' : m.HasCoefficient A k' b') : k = k' ∧ b =ᶠ[𝓝 0] b' := by
  have he := mul_right_cancel₀ (A.pos q).ne' (tendsto_nhds_unique h.limit h'.limit)
  subst k'
  refine ⟨rfl,?_⟩
  filter_upwards [h.2.at_zero,h'.2.at_zero] with s hs hs'
  exact tendsto_nhds_unique hs.1 hs'.1

theorem HasCoefficient.trace_formula {m : LocalData R G q d} (h : m.HasCoefficient A k b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ),
      let x := (1-ε) • (q+s • d)
      0 < BF R q x ∧ b s = (1-ε) * Riemann.correction R G x + ε * m.motion (ε,s) +
        ε*(1-ε)*traceBF R q x / BF R q x := by
  filter_upwards [m.coefficients A,m.small_center,self_mem_nhdsWithin] with ε hh hk hp
  obtain ⟨hl,B,k',hb,-⟩ := hh
  have he : 0 < ε := hp
  obtain ⟨j⟩ := m.flow.interior _ (m.line.interior (sub_pos.mpr hl) (sub_lt_self _ he))
  filter_upwards [(h.common hb).2,m.first_balance j A B he hl hk.2,principal_positive R q d he hl]
    with s hs ha hP
  exact ⟨hP,hs.trans ha⟩

end LocalData

end
end PolarHeat.Stratum
