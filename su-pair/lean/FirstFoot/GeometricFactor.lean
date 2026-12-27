/-
The complementary angle and strictly decreasing symmetric symbol of a geometric factor.
-/
import FirstFoot.GeometricTransform
import FirstFoot.LinearFactor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {a θ x : ℝ}

theorem geom_face (hθ : θ ∈ Set.Ioo 0 π) (hx : exp x ∈ Set.Ioo 0 1) :
    (geom hx).Faces θ (atom (π-θ) x) := by
  obtain ⟨he,ho⟩ := geo_eq hx θ
  refine faces_linear (show π-θ ∈ Set.Ioo 0 π from
    ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩)
    (div_pos (sub_pos.mpr hx.2) (geoDen_pos hx θ)) ?_ ?_
  · rw [he,cos_pi_sub]
    ring
  rw [ho,sin_pi_sub]
  ring

theorem geom_pair (ha : a ∈ Set.Ioo 0 1) :
    ((geom ha).plus (geom ha).flip).evenPart = fun θ => (1-a)^2/geoDen a θ := by
  funext θ
  obtain ⟨he,ho⟩ := geo_eq ha θ
  rw [sym_even,he,ho]
  have hd := geoDen_pos ha θ
  field_simp
  unfold geoDen
  linear_combination a^2*(1-a)^2*(sin_sq_add_cos_sq θ)

theorem geom_sym (ha : a ∈ Set.Ioo 0 1) : ((geom ha).plus (geom ha).flip).DecreasingSymbol := by
  have hb := sub_pos.mpr ha.2
  have h0 := ha.1
  refine ⟨Symmetric.reflect _,?_,?_⟩
  · intro θ _
    rw [geom_pair]
    exact div_pos (sq_pos_of_pos hb) (geoDen_pos ha θ)
  intro θ hθ
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd := ((geom ha).plus (geom ha).flip).even_deriv θ
  have he : HasDerivAt (geoDen a) (2*a*sin θ) θ := by
    refine ((((hasDerivAt_cos θ).const_mul (2*a)).const_sub 1).add_const (a^2)).congr_deriv ?_
    ring
  rw [geom_pair] at hd
  have ht := hd.unique ((hasDerivAt_const θ ((1-a)^2)).div he (geoDen_pos ha θ).ne')
  rw [zero_mul,zero_sub,neg_div,neg_inj] at ht
  rw [ht]
  have h := geoDen_pos ha θ
  positivity

end IntegerLaw

end
end HeatKernel.FirstFoot
