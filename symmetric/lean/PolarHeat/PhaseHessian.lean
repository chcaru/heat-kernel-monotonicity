/-
Removing the spatial heat phase contributes exactly the Euclidean quadratic Hessian with negative sign.
-/
import PolarHeat.OffLogIdentity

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

lemma log_spatial (ht : 0 < t) (hp : ∀ y, 0 < G t y) (u v : V) :
    second (log ∘ G t) x u v + ⟪u,v⟫/(2*t) =
      second (log ∘ a.package.profile t) x u v := by
  have h := a.log_germ ht hp
  have hd : ContDiffAt ℝ 2 (log ∘ a.package.profile t) x := by
    refine (a.package.regular ht).contDiffAt.log ?_
    rw [a.package.profile_eq.self_of_nhds t ht]
    exact (mul_pos (mul_pos (hp _) a.package.positive) (reversePulse_pos _ ht _)).ne'
  have he : ContDiffAt ℝ 2 (heatPhase : V → ℝ) x := heatPhase_smooth.contDiffAt.of_le (by decide)
  have hf : ContDiffAt ℝ 2 (t⁻¹ • (heatPhase : V → ℝ)) x := he.const_smul t⁻¹
  have hh := congrArg (fun L : Form V => L u v) (h.fderiv (𝕜 := ℝ)).fderiv_eq
  rw [show second (log ∘ G t) x u v = _ from hh]
  change second (_ - fun _ => _) x u v + _ = _
  rw [second_sub (u := log ∘ a.package.profile t - t⁻¹ • heatPhase) (hd.sub hf) contDiffAt_const,second_sub hd hf,second_scalar he,heatPhase_second]
  have hc (r : ℝ) : second (fun _ : V => r) x u v = 0 := by simp [second]
  rw [hc]
  ring

end InteriorAt
end
end PolarHeat.Riemann
