/-
A single open neighborhood, constant and threshold control the value and both spatial derivatives of the relative remainder.
-/
import PolarHeat.RelativeIdentity

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

include a in
theorem uniform [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ H : ℝ → V → ℝ,
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ U,
      G t y = (heatMass R G)⁻¹ * pulse (exponent R) t y * amp R y * (1 + H t y) ∧
      ContDiffAt ℝ 2 (H t) y ∧ Spatial.size (H t) y ≤ C * t := by
  obtain ⟨C,hC,h⟩ := a.relative_limit.bound
  obtain ⟨T,hT,P,hP,hb⟩ := eventually_prod_iff.mp h
  obtain ⟨U,hu,ho,hm⟩ := _root_.mem_nhds_iff.mp (hP.and a.relative_formula)
  refine ⟨C,hC,U,ho.mem_nhds hm,ho,fun t => t • a.relative t,?_⟩
  filter_upwards [hT,self_mem_nhdsWithin] with t ht hp y hy
  obtain ⟨hd,he⟩ := hb ht (hu hy).1
  refine ⟨(hu hy).2 t hp,hd.const_smul t,?_⟩
  rw [Spatial.size_scale hd hp,mul_comm C]
  exact mul_le_mul_of_nonneg_left he (le_of_lt hp)

end InteriorAt
end
end PolarHeat.Riemann
