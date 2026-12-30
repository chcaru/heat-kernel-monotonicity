/-
The lower endpoint of the normalized approximation and its first positive coefficient.
-/
import PolarHeat.WholeHeatIntegral
import PolarHeat.InitialExpansion
import PolarHeat.PrincipalTrace

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

open MeasureTheory
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ}
    [Finite (stabilizer R q)]

namespace LocalData
variable (m : LocalData R G q d) {r : ℝ}

omit [MeasurableSpace V] [BorelSpace V] [Finite (stabilizer R q)] in
lemma cutoff_on_line :
    ∀ᶠ s : ℝ in 𝓝 0, m.χ (s • d) = 1 := by
  have ht : Tendsto (fun s : ℝ => s • d) (𝓝 0) (𝓝 0) := by
    simpa using! (show Continuous (fun s : ℝ => s • d) by fun_prop).tendsto 0
  exact ht.eventually m.cut.near

theorem full_limit (h : AffineHeat R G q) (ht : 0 < t) (s : ℝ) :
    Tendsto (fun r => m.full t r s) (𝓝[>] 0) (𝓝 (m.χ (s • d) * m.a.U G t (s • d))) := by
  have hm := mass_pos m.flow q (Finset.Subset.refl _)
  have he := (m.I_start ht s).div_const (mass R q (incident R q))
  rw [start,mul_div_cancel_left₀ _ hm.ne'] at he
  refine he.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  exact (m.full_eq h hr.1 hr.2 _).symm

omit [Finite (stabilizer R q)] in
lemma zeroTerm_pos {ε : ℝ} (j : InteriorAt R ((1-ε) • q) G)
    (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    0 < m.zeroTerm j 0 := by
  obtain ⟨A⟩ := product_germ R q
  obtain ⟨B⟩ := wall_germ R q he
  rw [(m.zeroTerm_eq A B j he hl hk).self_of_nhds]
  exact mul_pos (leading_pos j he hl m.flow) (A.pos _)

end LocalData

end
end PolarHeat.Stratum
