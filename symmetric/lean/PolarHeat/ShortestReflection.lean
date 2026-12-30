/-
Shortest vectors are an equal-length crystallographic system and their reflections preserve the lattice.
-/
import PolarHeat.ADEDecomposition

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V}
    {t s r : ℝ} {x y q v w z : V}

variable (m : Minimum L r) (h : TriangleLaw L)

open Harmonic
include m h

theorem Minimum.root_integer (hx : x ∈ Roots L r) (hy : y ∈ Roots L r) :
    ∃ k : ℤ,2 * ⟪x,y⟫ / ‖x‖^2 = k := by
  have hn := (mul_pos two_pos m.pos).ne'
  rw [hx.2]
  rcases m.inner_cases h hx hy with he|he|he|he|he
  · subst y;exact ⟨2,by rw [real_inner_self_eq_norm_sq,hx.2,mul_div_cancel_right₀ _ hn];norm_num⟩
  · subst x
    exact ⟨-2,by rw [inner_neg_left,real_inner_self_eq_norm_sq,hy.2];push_cast;field_simp [m.pos.ne']⟩
  · exact ⟨1,by rw [he,div_self hn,Int.cast_one]⟩
  · exact ⟨-1,by rw [he,mul_neg,neg_div,div_self hn];norm_num⟩
  exact ⟨0,by simp [he]⟩

theorem Minimum.reflected (hx : x ∈ Roots L r) (hy : y ∈ Roots L r) :
    Harmonic.reflect x y ∈ Roots L r := by
  refine ⟨?_,by rw [LinearIsometryEquiv.norm_map];exact hy.2⟩
  obtain ⟨k,hk⟩ := m.root_integer h hx hy
  rw [Harmonic.reflect,Mirror.linear_eq]
  simp only [hk,Int.cast_smul_eq_zsmul]
  exact L.sub_mem hy.1 (L.smul_mem k hx.1)
end
end PolarHeat
