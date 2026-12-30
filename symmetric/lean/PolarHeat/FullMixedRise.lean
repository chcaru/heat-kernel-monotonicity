/-
For every rank except four the gradient of the first band already yields a rise.
-/
import PolarHeat.FirstGradient

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ} {b t : ℝ}

lemma mixed_gradient (h : Chart r f) (hn : 2 ≤ n) (a : TypeA.Leading D t (mixedSum r f)) :
    ∃ c : ℝ, 0 < c ∧ Gradient f (fderiv ℝ (D.layer (rate t)) (center f)) (c*common n) := by
  obtain ⟨_,_,_,z,c,hc,he⟩ := a
  have hv (i) : fderiv ℝ (D.layer (rate t)) (center f) (f i) =
      c * (if i = 0 then (0:ℝ) else common n) := by
    have hd := fixed_line ((D.layer_smooth (rate t)).differentiable (by simp) (center f)) (f i)
    simp only [he] at hd
    exact hd.unique (((common_partial h hn i).const_mul c).const_add z)
  exact ⟨c,hc,by rw [hv,if_pos rfl,mul_zero],fun i hi => by rw [hv,if_neg hi]⟩

theorem full_rise [DiscreteTopology (half f)] [IsZLattice ℝ (half f)]
    (h : Family r s l m f R) (hn : 2 ≤ n) (hn' : n ≠ 3) (law : Law (half f) R D) :
    NormalRise (half f) D.profile := by
  have ha := h.full_term hn law
  obtain ⟨c,hc,hg⟩ := mixed_gradient h.toChart hn ha
  exact point_rise h.toChart hn (constant_before ha.2.1 _) hg
    (mul_ne_zero hc.ne' (mt (common_zero hn).mp hn'))

lemma full_four {g : Fin (3+1) → V} [DiscreteTopology (half g)] [IsZLattice ℝ (half g)]
    (h : Family r s l m g R) (law : Law (half g) R D) :
    fderiv ℝ (D.layer (rate (mixedCost 3 r s l m))) (center g) = 0 := by
  have ha := h.full_term (by decide) law
  obtain ⟨c,_,hg⟩ := mixed_gradient h.toChart (by decide) ha
  rw [(common_zero (by decide)).mpr rfl,mul_zero] at hg
  exact hg.zero h.toChart

end Full

end
end PolarHeat.ClassicalType
