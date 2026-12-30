/-
The simple roots give a connected weighted diagram with a positive strict potential.
-/
import PolarHeat.DiagramWeights

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Frame
variable (f : Frame R q)
include f

theorem diagram : ∃ G : Graph (Vertex R q), ∀ a b, G.w a b = link a.val b.val := by
  obtain ⟨d,hd,he⟩ := f.coefficients
  have hp (x : Vertex R q) := norm_pos_iff.mpr (f.ne x.property.1.1)
  refine ⟨⟨fun a b => link a.val b.val,fun a => d a * ‖a.val‖,
    fun _ _ => link_sym ..,fun a => link_self (f.ne a.property.1.1),?_,?_,
    fun a => mul_pos (hd a) (hp a),?_,?_⟩,fun _ _ => rfl⟩
  · intro x y hn
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (f.obtuse x.property y.property (hn ∘ Subtype.ext))) (mul_pos (hp x) (hp y)).le
  · intro x y
    exact f.whole x.property.1.1 y.property.1.1
  · intro x
    have hv : ∑ y, link x.val y.val * (d y * ‖y.val‖) = -2/‖x.val‖ * ⟪x.val,q⟫ := by
      conv_rhs => rhs; rhs; rw [← he]
      rw [inner_sum,mul_sum]
      apply sum_congr rfl
      intro y _
      rw [link,real_inner_smul_right]
      have := hp y
      field_simp
    rw [hv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (hp x)) x.property.1.2
  intro P h0 hc a
  let T := fun v => ∀ h : v ∈ base R q, P ⟨v,h⟩
  apply f.connected T _ _ a.property a.property
  · obtain ⟨b,hb⟩ := h0
    exact ⟨b.val,b.property,fun _ => hb⟩
  intro x hx hpx y hy hn _
  by_cases e : x = y
  · subst y; exact hpx hx
  exact hc ⟨x,hx⟩ (hpx hx) ⟨y,hy⟩ ((link_pos (f.ne hx.1.1) (f.ne hy.1.1)).mpr
    (lt_of_le_of_ne (f.obtuse hx hy e) hn))

end Frame

end
end PolarHeat.Dynkin
