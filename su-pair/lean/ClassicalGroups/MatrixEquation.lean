/-
The classical matrix heat equation for every positive time, pole,
and trace-orthonormal basis, including singular group elements.
-/
import ClassicalGroups.Translate

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E} (h : Axes M.T X)

theorem identity_regular (ht : 0 < t) : Regular 2 (M.heat t 1) :=
  M.profile_regular (radial_profile M.G ht)

theorem heat_regular (ht : 0 < t) (P : M.El) : Regular 2 (M.heat t P) := by
  rw [funext (M.heat_shift ht P)]
  exact (M.identity_regular ht).translate _

include h

theorem lap_identity (ht : 0 < t) (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    M.derivative t (b.rotate θ) = h.laplacian (M.heat t 1) (b.rotate θ) := by
  have hd : Continuous M.data := M.data_cont
  have hv : Continuous (M.derivative t) := by
    refine continuous_iff_continuousAt.mpr fun P => ?_
    exact (speed_joint M.G ht (M.data P)).comp (x := P)
      (f := fun Q => (t,M.data Q)) (continuousAt_const.prodMk hd.continuousAt)
  apply cancel_jacobian M.G (hv.comp (rotation_cont b))
    ((h.lap_cont (M.identity_regular ht)).comp (rotation_cont b)) _ θ
  intro u
  change M.G.jacobian u * speed M.G t (M.data (b.rotate u)) = _
  rw [M.data_rotate]
  have he := ((heat_angle_time M.G ht u).const_mul (M.G.jacobian u)).unique
    (M.G.angular_heat ht u)
  exact he.trans (M.profile_lap (radial_profile M.G ht) h b u)

theorem generator (ht : 0 < t) (P Q : M.El) :
    h.laplacian (M.heat t P) Q = M.derivative t (P⁻¹ * Q) := by
  obtain ⟨b,θ,_,he⟩ := turn_exists M.rank_pos (extra_le M.G) M.dim (P⁻¹ * Q)
  rw [funext (M.heat_shift ht P),h.translate,← he,M.lap_identity h ht]

theorem equation (ht : 0 < t) (P Q : M.El) :
    HasDerivAt (fun s => M.heat s P Q) (h.laplacian (M.heat t P) Q) t := by
  rw [M.generator h ht]
  exact M.heat_time ht P Q

theorem character_lap (K : Fin M.r → ℕ) (P : M.El) :
    h.laplacian (M.value (M.G.character K)) P = -M.G.eigen K * M.value (M.G.character K) P := by
  obtain ⟨b,θ,_,rfl⟩ := turn_exists M.rank_pos (extra_le M.G) M.dim P
  have hc := character_profile M.G K
  have hv := M.profile_regular hc
  apply cancel_jacobian M.G ((h.lap_cont hv).comp (rotation_cont b))
    (continuous_const.mul (hv.cont.comp (rotation_cont b))) _ θ
  intro u
  change M.G.jacobian u * h.laplacian _ (b.rotate u) =
    M.G.jacobian u * (-M.G.eigen K * M.value _ (b.rotate u))
  rw [← M.profile_lap hc,mul_left_comm _ (-M.G.eigen K),M.profile_turn hc]
  exact (M.G.testMode_flux K).laplacian u
end Model

end Polar
end
end HeatKernel.ClassicalGroups
