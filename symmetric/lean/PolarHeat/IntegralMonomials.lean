/-
Identify the angular monomials of the coordinate torus with integral exponential frequencies.
-/
import PolarHeat.ExponentialOrbits
import PolarHeat.FlatHomeo
import PolarHeat.Unfold

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open UnitAddTorus Module
variable [FiniteDimensional ℝ V] {d : ℕ} (b : Basis (Fin d) ℝ V)
    {F G : V → ℂ}

def Exponentials (L : Submodule ℤ V) :=
  Submodule.span ℂ (exponential '' {v | integerOn L v})

lemma frequency_integral (m : Fin d → ℤ) : integerOn (periods b) (frequency b m) := by
  intro x hx
  rw [periods,Basis.mem_span_iff_repr_mem] at hx
  choose c hc using hx
  refine ⟨∑ i, m i * c i,?_⟩
  rw [frequency_inner]
  push_cast
  exact sum_congr rfl fun i _ => by rw [← hc];rfl

lemma monomial (m : Fin d → ℤ) :
    (fun x => mFourier m (wrap b x)) ∈ Exponentials (periods b) := by
  refine Submodule.subset_span ⟨-frequency b m,stable_neg (frequency_integral b m),?_⟩
  funext x
  rw [PolarHeat.wave,exponential,inner_neg_left,neg_mul,neg_mul,mul_neg]

lemma coordinates (h : Continuous F) (hp : ∀ x, ∀ z ∈ periods b, F (x-z) = F x) :
    ∃ f : C(UnitAddTorus (Fin d),ℂ), ∀ x, f (wrap b x) = F x := by
  let g := F ∘ Function.surjInv (wrap_quotient b).surjective
  have he : g ∘ wrap b = F := by
    funext x
    let y := Function.surjInv (wrap_quotient b).surjective (wrap b x)
    have hy : wrap b y = wrap b x := Function.surjInv_eq ..
    have ht := hp y _ ((wrap_eq b _ _).mp hy)
    rw [sub_sub_cancel] at ht
    exact ht.symm
  exact ⟨⟨g,(wrap_quotient b).isQuotientMap.continuous_iff.mpr (he.symm ▸ h)⟩,congrFun he⟩

end
end PolarHeat.Harmonic
