/-
Joint convergence transfers through logarithms with a positive limiting value.
-/
import PolarHeat.SpatialLogarithm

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

namespace Spatial

lemma Limit.logarithm (h : Limit x G g) (hp : 0 < g x) :
    Limit x (fun t => log ∘ G t) (log ∘ g) := by
  have he : ∀ᶠ p in atStart x, 0 < G p.1 p.2 := h.value.eventually (lt_mem_nhds hp)
  refine ⟨(he.and h.regular).mono fun _ ha => ha.2.log ha.1.ne',h.smooth.log hp.ne',
    h.value.log hp.ne',?_,?_⟩
  · intro v
    rw [log_gradient h.smooth hp]
    refine ((h.first v).div h.value hp.ne').congr' ?_
    filter_upwards [he,h.regular] with p h₁ h₂ using (log_gradient h₂ h₁ v).symm
  intro u v
  rw [log_hessian h.smooth hp]
  refine (((h.mixed u v).div h.value hp.ne').sub
    (((h.first u).div h.value hp.ne').mul ((h.first v).div h.value hp.ne'))).congr' ?_
  filter_upwards [he,h.regular] with p h₁ h₂ using (log_hessian h₂ h₁ u v).symm

end Spatial
end
end PolarHeat.Riemann
