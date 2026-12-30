/-
An orthogonal map whose displacements are collinear is the corresponding reflection or the identity.
-/
import PolarHeat.WeylAction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

lemma forced_reflection (ha : a ≠ 0) (hn : y ≠ x) (he : ‖y‖ = ‖x‖)
    (h : ∃ t : ℝ, y-x = t • a) : y = reflect a x := by
  obtain ⟨t,ht⟩ := h
  have hu := sub_eq_iff_eq_add.mp ht
  have hp : t ≠ 0 := fun e => hn (by simpa [e] using hu)
  have hs := congrArg (fun r : ℝ => r^2) he
  rw [hu,norm_add_sq_real,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hs
  have hh : t = -height a x := by
    rw [height_eq,real_inner_comm,← neg_div]
    apply (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))).mpr
    apply mul_left_cancel₀ hp
    nlinarith
  rw [hu,hh,neg_smul,reflect_eq,sub_eq_add_neg,add_comm]

lemma reflection_or_id (ha : a ≠ 0) (h : ∀ x, ∃ t : ℝ, T x - x = t • a) :
    T = reflect a ∨ T = 1 := by
  by_cases e : ∀ x, T x = x
  · exact Or.inr (LinearIsometryEquiv.ext e)
  push Not at e
  obtain ⟨x,hx⟩ := e
  have he := forced_reflection ha hx (T.norm_map _) (h x)
  left
  apply LinearIsometryEquiv.ext
  intro y
  by_cases hy : T y = y
  · have hn : T (y+x) ≠ y+x := by rw [map_add,hy];exact fun h => hx (add_left_cancel h)
    have hm := forced_reflection ha hn (T.norm_map _) (h _)
    rw [map_add,map_add,he] at hm
    exact add_right_cancel hm
  exact forced_reflection ha hy (T.norm_map _) (h _)

end
end PolarHeat.Harmonic
