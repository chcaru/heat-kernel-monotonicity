/-
A root rotation acts within its own side. The bracket identity eliminates mixed curvature.
-/
import PolarHeat.ComplementarySides

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

omit [FiniteDimensional ℝ T] in
theorem side_stable (ha : A ∈ M.k) (hf : ∀ x : F, x ∈ Sᗮ → Commute A (M.P x))
    (hv : v ∈ M.side S) : M.ad A v ∈ M.side S := by
  intro x hx
  have he : M.ad A x = 0 := by
    apply M.inj
    rw [M.P_ad ha,Ring.lie_def,(hf x hx).eq,sub_self,map_zero]
  constructor
  · simpa only [he,inner_zero_left,add_zero] using M.ad_skew ha x v
  rw [M.P_ad ha,Ring.lie_def]
  have hc := (hv x hx).2
  have hd := (hf x hx).symm
  exact (hd.mul_right hc).sub_right (hc.mul_right hd)

theorem side_ad (p : M.Partition h S) (ha : A ∈ M.k)
    (hf : ∀ x : F, x ∈ S → Commute A (M.P x)) (hv : v ∈ M.side S) :
    M.ad A v ∈ M.side S := by
  have hx : M.ad A v ∈ (M.side S)ᗮᗮ := by
    intro w hw
    have hs : M.ad A w ∈ (M.side S)ᗮ := by
      rw [M.side_orthogonal h p] at hw ⊢
      exact M.side_stable ha (by rwa [orthogonal_orthogonal]) hw
    have he := M.ad_skew ha w v
    rw [real_inner_comm v (M.ad A w),hs v hv,add_zero] at he
    exact he
  rwa [orthogonal_orthogonal] at hx

theorem side_commute_root (p : M.Partition h S) (hv : v ∈ M.side S)
    (hi : M.weight h i ∈ Sᗮ) (hw : w ∈ M.joint i.1) :
    Commute (M.P v) (M.P w) := by
  let Z := M.rotationGen h i w
  have ha : Z ∈ M.k := M.rotation_mem h i w
  have hf : ∀ x : F, x ∈ S → Commute Z (M.P x) := by
    intro x hx
    have he := M.generator_bracket h i hw x
    rw [real_inner_comm,hi x hx,zero_smul,Ring.lie_def] at he
    exact sub_eq_zero.mp he
  let b := M.normal h i
  have hb : b ∈ Sᗮ := Sᗮ.smul_mem _ hi
  have he := ((M.side_ad h p ha hf hv) b hb).2
  rw [M.P_ad ha,Ring.lie_def,commute_iff_eq] at he
  have hx : M.P w = ⁅Z,M.P b⁆ := by
    unfold Z
    rw [M.generator_bracket h i hw,show ⟪M.weight h i,b⟫ = 1 from
      M.normal_inner h i,one_smul]
  rw [hx,Ring.lie_def,commute_iff_eq]
  have hg := (hv b hb).2.eq
  apply sub_eq_zero.mp
  calc
    _ = M.P b * (Z * M.P v - M.P v * Z) - (Z * M.P v - M.P v * Z) * M.P b +
        Z * (M.P v * M.P b - M.P b * M.P v) - (M.P v * M.P b - M.P b * M.P v) * Z := by
      noncomm_ring
    _ = 0 := by rw [he,hg]; simp

end SymmetricPair
end
end PolarHeat
