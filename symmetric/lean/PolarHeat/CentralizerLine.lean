/-
Infinitesimal stabilizers of the flat act trivially on a one-dimensional root space.
-/
import PolarHeat.ThreeShortAxes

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

theorem root_line (hd : finrank ℝ (M.rootSpace a) = 1) (hu : u ∈ M.rootSpace a)
    (hn : u ≠ 0) (hv : v ∈ M.rootSpace a) : ∃ t : ℝ, t • u = v := by
  let x : M.rootSpace a := ⟨u,hu⟩
  have hx : x ≠ 0 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hd ⟨v,hv⟩
  exact ⟨t,congrArg Subtype.val ht⟩

variable {M}

theorem Centralizer.fixes_line (e : M.Centralizer F A)
    (hd : finrank ℝ (M.rootSpace a) = 1) (hu : u ∈ M.rootSpace a) :
    M.ad A u = 0 := by
  rcases eq_or_ne u 0 with rfl|hn
  · exact map_zero _
  obtain ⟨t,ht⟩ := M.root_line hd hu hn (e.preserves hu)
  have hs := M.ad_skew e.mem u u
  rw [← ht,real_inner_smul_left,real_inner_smul_right] at hs
  have hp := inner_self_ne_zero (𝕜 := ℝ) |>.mpr hn
  have he : t = 0 := (mul_eq_zero.mp (by linarith : t * ⟪u,u⟫ = 0)).resolve_right hp
  rw [← ht,he,zero_smul]

end SymmetricPair
end
end PolarHeat
