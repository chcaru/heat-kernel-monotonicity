/-
The image of one root space acting on a fixed vector and its invariance under the corresponding centralizer.
-/
import PolarHeat.CentralizerAction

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
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

def swing (a : F) (x : T) : T →ₗ[ℝ] T where
  toFun u := M.spin a u x
  map_add' u v := by
    apply M.inj
    simp only [M.P_spin,map_add,gen,Bracket.add_right,Bracket.add_left]
  map_smul' t u := by
    apply M.inj
    simp only [M.P_spin,map_smul,gen,Bracket.smul_left,Bracket.smul_right,RingHom.id_apply]

def sweep (a : F) (x : T) := (M.rootSpace a).map (M.swing a x)

theorem mem_sweep (hu : u ∈ M.rootSpace a) (x : T) : M.spin a u x ∈ M.sweep a x :=
  ⟨u,hu,rfl⟩

theorem Centralizer.stable {M : SymmetricPair T H} (e : M.Centralizer F A)
    (hv : M.ad A v = 0) (hu : u ∈ M.sweep a v) : M.ad A u ∈ M.sweep a v := by
  obtain ⟨w,hw,rfl⟩ := hu
  change M.ad A (M.spin a w v) ∈ M.sweep a v
  rw [e.with_spin,hv,map_zero,add_zero]
  exact M.mem_sweep (e.preserves hw) _

theorem Centralizer.second {M : SymmetricPair T H} (e : M.Centralizer F A)
    (hd : ∀ x ∈ M.rootSpace b, M.ad A x = 0) (hv : v ∈ M.rootSpace b)
    (hu : u ∈ M.sweep a v) (d : M.Centralizer F B) (hb : M.ad B u = 0) :
    M.ad B (M.ad A u) ∈ M.sweep a v := by
  have he : M.ad ⁅B,A⁆ v = 0 := by
    rw [M.ad_bracket d.mem e.mem,hd _ hv,map_zero,hd _ (d.preserves hv),sub_zero]
  have ht := (d.bracket e).stable he hu
  rwa [M.ad_bracket d.mem e.mem,hb,map_zero,sub_zero] at ht

theorem sweep_rank [FiniteDimensional ℝ T] (a : F) (v : T) :
    finrank ℝ (M.sweep a v) ≤ finrank ℝ (M.rootSpace a) := finrank_map_le _ _
end SymmetricPair
end
end PolarHeat
