/-
The quotient distance is induced by the descended Riemannian tensor.
-/
import PolarHeat.DescentSpeeds
import PolarHeat.OrbitRays

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {Y : Type} [MetricSpace Y] {p : X → Y} {v w : T} {y : Y}
open Set Metric Riemann

namespace Descent
variable {q} (c : q.Descent p)
open Bundle Manifold
open scoped Manifold
variable [CompactSpace X]

omit [CompactSpace X] in
include c in
lemma between (x y : Y) :
    ∃ u v, p (q.move (M.travel u) (q.exp 0)) = x ∧ p (q.move (M.travel u) (q.exp v)) = y ∧
      ‖v‖ = dist x y := by
  obtain ⟨u,rfl⟩ := c.hits x
  obtain ⟨b,rfl⟩ := c.cover.1 y
  obtain ⟨z,hz,hd⟩ := (c.distance (q.exp u) b).1
  let e := q.move (M.travel u)
  obtain ⟨v,hv,hn⟩ := q.shortest (e.symm z)
  refine ⟨u,v,by rw [q.zero,q.shift_pole],?_,?_⟩
  · rw [hv]
    change p (e (e.symm z)) = _
    rw [IsometryEquiv.apply_symm_apply]
    exact hz
  rw [hn,← e.dist_eq,IsometryEquiv.apply_symm_apply,show e q.o = _ from q.shift_pole u]
  exact hd

variable [FiniteDimensional ℝ T]

theorem upper (x y : Y) :
    letI := c.atlas
    letI := c.manifold
    letI := c.speeds.tensor
    riemannianEDist 𝓘(ℝ,T) x y ≤ edist x y := by
  letI := c.atlas
  letI := c.manifold
  letI := c.speeds.tensor
  obtain ⟨a,v,hx,hy,he⟩ := c.between x y
  let γ := fun t : ℝ => p (q.move (M.travel a) (q.exp (t • v)))
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,T) ∞ γ :=
    (c.shifted_smooth a).comp (show ContDiff ℝ ∞ (fun t : ℝ => t • v) by fun_prop).contMDiff
  refine c.speeds.upper (c := γ) (by simpa [γ] using hx) (by simpa [γ] using hy)
    (hc.of_le (by simp)).contMDiffOn ?_
  intro t _
  rw [← he]
  refine ((q.ray v).ratio t).congr' ?_
  have ht := c.constant_length a (a := fun b : ℝ => (t+b) • v) (by fun_prop)
  simp only [add_zero] at ht
  filter_upwards [ht] with b hb
  simp only [γ,hb]

theorem intrinsic :
    letI := c.atlas
    letI := c.manifold
    letI := c.speeds.tensor
    IsRiemannianManifold 𝓘(ℝ,T) Y := by
  letI := c.atlas
  letI := c.manifold
  letI := c.speeds.tensor
  exact ⟨fun x y => le_antisymm (c.speeds.lower x y) (c.upper x y)⟩

end Descent
end Orbit
end SymmetricPair
end
end PolarHeat
