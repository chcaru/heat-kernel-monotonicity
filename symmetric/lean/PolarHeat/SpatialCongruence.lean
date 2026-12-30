/-
The pointwise norm of a spatial two-jet only depends on its germ.
-/
import PolarHeat.NormalizedIdentity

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

theorem Spatial.size_congr (h : f =ᶠ[𝓝 x] g) : Spatial.size f x = Spatial.size g x := by
  have he : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  rw [size,size,h.self_of_nhds,he.self_of_nhds,he.fderiv_eq]

namespace InteriorAt
variable (a : InteriorAt R x G)
include a

theorem off_local [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atStart x, ContDiffAt ℝ 2 (offError R G p.1) p.2 ∧
      Spatial.size (offError R G p.1) p.2 ≤ C * p.1^2 := by
  obtain ⟨C,hC,hb⟩ := a.normalized_limit.bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,atStart_pos,tendsto_snd.eventually a.off_germ.eventually_nhds] with p hp ht he
  have hg : offError R G p.1 =ᶠ[𝓝 p.2] (p.1^2 • a.normalizedTail p.1) :=
    he.mono fun _ hy => hy _ ht
  refine ⟨(hp.1.const_smul (p.1^2)).congr_of_eventuallyEq hg,?_⟩
  rw [Spatial.size_congr hg,Spatial.size_scale hp.1 (by positivity),mul_comm C]
  exact mul_le_mul_of_nonneg_left hp.2 (sq_nonneg _)

end InteriorAt

end
end PolarHeat.Riemann
