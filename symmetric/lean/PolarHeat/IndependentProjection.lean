/-
Projection-stable periods and exact separation of the nearest-point problem.
-/
import PolarHeat.Nearest
import PolarHeat.FlatPartition

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

def IndependentPeriods (L : Submodule ℤ V) (S : Submodule ℝ V) : Prop :=
  ∀ z ∈ L, S.starProjection z ∈ L

namespace IndependentPeriods

variable (p : IndependentPeriods L S)
include p

theorem decompose {z : V} (hz : z ∈ L) :
    ∃ a ∈ S, ∃ b ∈ Sᗮ, a ∈ L ∧ b ∈ L ∧ z = a+b :=
  ⟨_,S.starProjection_apply_mem z,_,sub_starProjection_mem_orthogonal z,
    p z hz,L.sub_mem hz (p z hz),(add_sub_cancel ..).symm⟩

theorem swap : IndependentPeriods L Sᗮ := by
  intro z hz
  obtain ⟨a,ha,b,hb,_,hl,rfl⟩ := p.decompose hz
  rw [map_add,(Sᗮ.starProjection_apply_eq_zero_iff).mpr (by rwa [orthogonal_orthogonal]),
    starProjection_eq_self_iff.mpr hb,zero_add]
  exact hl

theorem nearest (hx : x ∈ S) {z : V} (hz : Nearest L x z) : z ∈ S := by
  obtain ⟨a,ha,b,hb,h₁,_,rfl⟩ := p.decompose hz.1
  have ht := hz.2 _ h₁
  have he := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht
  rw [← sub_sub,norm_sub_sq_real,hb _ (S.sub_mem hx ha)] at he
  have h0 : b = 0 := norm_eq_zero.mp (by nlinarith)
  rwa [h0,add_zero]

theorem sum_nearest (hx : x ∈ S) (hy : y ∈ Sᗮ) {v w : V}
    (hv : Nearest L x v) (hw : Nearest L y w) :
    Nearest L (x+y) (v+w) ∧ ‖x+y-(v+w)‖^2 = ‖x-v‖^2 + ‖y-w‖^2 := by
  have eq (a b : V) (ha : a ∈ S) (hb : b ∈ Sᗮ) :
      ‖x+y-(a+b)‖^2 = ‖x-a‖^2 + ‖y-b‖^2 := by
    rw [add_sub_add_comm,norm_add_sq_real,(Sᗮ.sub_mem hy hb) _ (S.sub_mem hx ha)]
    ring
  have he := eq v w (p.nearest hx hv) (p.swap.nearest hy hw)
  refine ⟨⟨L.add_mem hv.1 hw.1,?_⟩,he⟩
  intro z hz
  obtain ⟨a,ha,b,hb,h₁,h₂,rfl⟩ := p.decompose hz
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),he,eq a b ha hb]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hv.2 _ h₁) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hw.2 _ h₂) _)

end IndependentPeriods
end
end PolarHeat
