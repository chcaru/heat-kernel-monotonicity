/-
The strict spin case has a positive leading coefficient on the full cosine product.
-/
import PolarHeat.TieDerivative

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ}
variable [DiscreteTopology (even (n := 2) f)] [IsZLattice ℝ (even (n := 2) f)]

omit [FiniteDimensional ℝ V] [DiscreteTopology (even f)] [IsZLattice ℝ (even f)] in
lemma spin_as_product (x : V) : spinCos r (n := 2) f x =
    product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) x := by
  rw [spinCos,Fin.prod_univ_three]
  simp only [spinAngle,entry,product,spin,angle]

theorem spin_term (h : Family (n := 2) r s 0 m f R) (p : Law (even f) R D)
    (hs : halfPrice 2 m s < vectorPrice 2 m s) :
    TypeA.Leading D (minimum 2 r m s) (spinCos r f) := by
  have ha := (weights h).attained
  obtain ⟨A,hA,he,_,hm⟩ := p.first_packet ha
  obtain ⟨α,β,γ,hg,h₁,_⟩ := whole h rfl hA hm
  have hα : α = 0 := by
    by_contra hn
    have hh := h₁ hn
    rw [minimum,min_eq_right hs.le] at hh
    exact hs.ne ((div_left_inj' h.positive.ne').mp hh)
  rw [hα,zero_smul,zero_add] at hg
  have hb : β ≠ 0 := by
    intro e
    apply p.nonconstant ha
    simp [← he,hg,e]
  have hv : A.poly (f 0) ≤ A.poly 0 := by
    rw [A.at_zero]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (A.nonneg _) (cos_le_one _)
  have ha' := (edge h.toChart 0).2
  simp only [zero_smul,add_zero,mul_zero,cos_zero,one_pow] at ha'
  rw [hg] at hv
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,ha'] at hv
  have hβ : 0 < β := lt_of_le_of_ne (by
    simp [product,spin,angle] at hv
    linarith) hb.symm
  refine ⟨ha.positive,p.first ha.lower,p.nonconstant ha,γ,β,hβ,fun x => ?_⟩
  rw [← he,hg,spin_as_product]
  simp [add_comm]

end
end PolarHeat.ClassicalType.Band
