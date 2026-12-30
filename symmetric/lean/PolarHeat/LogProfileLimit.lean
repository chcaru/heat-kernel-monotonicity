/-
Once the Gaussian is factored out the logarithmic Hessian tends to the log-Jacobian Hessian.
-/
import PolarHeat.SpatialLimitLog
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

lemma zero_pos : 0 < a.F 0 x := by
  rw [a.base.self_of_nhds]
  exact exp_pos _

lemma joint_profile : Spatial.Limit x a.package.profile (a.F 0) := by
  have hh : 2 < a.b := by have := a.order; omega
  exact ⟨atStart_pos.mono fun _ ht => (a.package.regular ht).contDiffAt,
    a.smooth_zero.contDiffAt.of_le (by decide),a.package.initial hh,
    a.package.gradient hh,a.package.hessian hh⟩

lemma log_limit (u v : V) :
    Tendsto (fun p => second (log ∘ a.package.profile p.1) p.2 u v)
      (atStart x) (𝓝 (second (logAmp R) x u v)) := by
  have he : log ∘ a.F 0 =ᶠ[𝓝 x] logAmp R := by
    filter_upwards [a.base] with y hy
    simp only [Function.comp_apply,hy,amp,log_exp]
  have hh : second (log ∘ a.F 0) x u v = second (logAmp R) x u v :=
    congrArg (fun L : Form V => L u v) (he.fderiv (𝕜 := ℝ)).fderiv_eq
  rw [←hh]
  exact (a.joint_profile.logarithm a.zero_pos).mixed u v

end InteriorAt
end
end PolarHeat.Riemann
