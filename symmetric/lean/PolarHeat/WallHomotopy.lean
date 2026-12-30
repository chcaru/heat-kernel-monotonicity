/-
A root half turn identifies the two rays at the midpoint of a coroot, relative to their endpoints.
-/
import PolarHeat.RayDeformation
import PolarHeat.RootRotation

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
variable [CompactSpace X] {v w z : T}

variable [FiniteDimensional ℝ T]

open Real Deck
theorem reversed_path (i : M.Root F) :
    q.Related (-((axis (M.roots h) i : F) : T)) ((axis (M.roots h) i : F) : T) := by
  obtain ⟨z,hz,hn⟩ := M.unit_root i
  let a := axis (M.roots h) i
  let A := M.rotationGen h i z
  let f := fun t : ℝ => M.action (flow A t) a
  have hf : Continuous f := (M.continuous_action a).comp (MatrixFlow.smooth.continuous.comp
    (show Continuous (fun t : ℝ => t • A) by fun_prop))
  have he (t : ℝ) : q.exp (f t) = q.exp a := by
    apply q.inj
    rw [q.image,q.image]
    unfold f
    rw [M.point_action (M.K_path (M.rotation_mem h i z) t)]
    exact M.fixes_wall h i hz a (real_inner_self_eq_norm_sq _) t
  have h₀ : f 0 = a := by simp [f,M.action_one]
  have h₁ : f (π / ‖M.weight h i‖) = -(a:T) := by
    change M.action (M.halfTurn h i z) ((axis (M.roots h) i : F) : T) = _
    unfold axis a
    simp only [axis,Submodule.coe_smul_of_tower,map_smul,roots,M.normal_reversed h i hz hn,
      smul_neg]
  rw [← show f (π / ‖M.weight h i‖) = -((axis (M.roots h) i : F) : T) from h₁]
  exact q.related_family hf continuous_const he 0 (h₀ ▸ Related.refl q a) _

end Orbit
end SymmetricPair
end
end PolarHeat
