/-
A curve starting in a clopen part stays there. Its lift through the inclusion has the same differentiability.
-/
import PolarHeat.ComponentPathSpeeds

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

open Function Set

theorem back [Nonempty Y] {x : X} (hx : x ∈ range p) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (invFun p) x := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨q,_,hc,he⟩ := h.inverse y
  apply hc.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  rw [show z = p (q z) from hz.symm,leftInverse_invFun h.embedding.injective]
  exact congrArg q hz.symm

variable [CompactSpace Y]

theorem remains {x z : X} (hx : x ∈ range p)
    (hz : riemannianEDist 𝓘(ℝ,E) x z < ⊤) : z ∈ range p := by
  obtain ⟨γ,ha,hb,hc,_⟩ := exists_lt_of_riemannianEDist_lt hz
  apply (isPreconnected_Icc.image γ hc.continuousOn).subset_isClopen
    ⟨h.closed,h.embedding.isOpen_range⟩ ⟨x,⟨0,by simp,ha⟩,hx⟩
  exact ⟨1,by simp,hb⟩

theorem lifts [Nonempty Y] {γ : ℝ → X} (hg : γ 0 ∈ range p)
    (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (invFun p ∘ γ) ∧ p ∘ (invFun p ∘ γ) = γ := by
  have hr (t : ℝ) : γ t ∈ range p := (isPreconnected_range hc.continuous).subset_isClopen
    ⟨h.closed,h.embedding.isOpen_range⟩ ⟨_,mem_range_self 0,hg⟩ (mem_range_self t)
  exact ⟨fun t => ((h.back (hr t)).of_le (by simp)).comp t (hc t),
    funext fun t => invFun_eq (hr t)⟩

end Part

end Components
end
end PolarHeat.Riemann
