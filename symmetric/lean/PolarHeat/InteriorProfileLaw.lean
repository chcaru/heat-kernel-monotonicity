/-
Exact time derivative and limiting radial operator on an interior heat profile.
-/
import PolarHeat.RightCoefficient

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

variable [FiniteDimensional ℝ V] {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

def speed (t : ℝ) :=
  radialOp R (a.package.profile t) x +
    (ampSlope R x x * a.package.profile t x - fderiv ℝ (a.package.profile t) x x) / t

lemma equation (hx : Generic R x) (ht : 0 < t)
    (hf : ContDiffAt ℝ 2 (G t) x)
    (h : HasDerivAt (fun s => G s x) (radialOp R (G t) x) t) :
    HasDerivAt (fun s => a.package.profile s x) (a.speed t) t := by
  let U (s : ℝ) := a.package.mass • G s
  have hu : HasDerivAt (fun s => U s x) (radialOp R (U t) x) t := by
    dsimp [U]
    rw [radial_scalar R hf]
    exact h.const_mul _
  have he := scaled_time hx (show ContDiffAt ℝ 2 (U t) x from contDiffAt_const.smul hf) hu ht
  have hp : a.package.profile t =ᶠ[𝓝 x] scaled (exponent R) U t := by
    filter_upwards [a.package.profile_eq] with y hy
    simp [hy _ ht,U,scaled,mul_comm]
  rw [speed,radial_agree R hp,hp.fderiv_eq,hp.self_of_nhds]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  simp [a.package.profile_eq.self_of_nhds _ hs,scaled,U,mul_comm]

set_option maxHeartbeats 650000 in
lemma radial_limit :
    Tendsto (fun t => radialOp R (a.package.profile t) x) (𝓝[>] (0:ℝ))
      (𝓝 (radialOp R (a.F 0) x)) := by
  have hb : 2 < a.b := by have := a.order;omega
  unfold radialOp
  refine Tendsto.add (tendsto_finsetSum _ ?_) (tendsto_finsetSum _ ?_)
  · intro i _
    exact (a.package.hessian hb (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i)).comp (atStart_fix x)
  intro i _
  exact ((a.package.gradient hb (R i).a).comp (atStart_fix x)).const_mul
    ((R i).m * π * cot ((R i).phase x))
end InteriorAt
end
end PolarHeat.Riemann
