/-
A change of flat coordinates carries the invariant functions and the classical polar eigenfunctions.
-/
import PolarHeat.PolarRestriction
import PolarHeat.MatchedOperator
import PolarHeat.SmoothFlat
import PolarHeat.MatchedCoroot

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Harmonic Riemann Stratum
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)

variable (c : ∀ v, v ∈ Λ ↔ A v ∈ L)

include r in
omit [Fintype ι] [Fintype κ] in
lemma equiv_reflection (i : ι) (v : V) :
    A ((Harmonic.generator Q i).val v) = (Harmonic.generator P (r.index i)).val (A v) := by
  have he : A (bounce (Q i).a v) = bounce (A (Q i).a) (A v) := by
    rw [bounce_apply,bounce_apply,map_sub,map_smul,A.norm_map,A.inner_map_map]
  rcases r.sign i with h|h
  · rw [h] at he
    exact he
  rw [h,bounce_neg] at he
  exact he

omit [Fintype ι] [Fintype κ] in
lemma backwards (c : ∀ v, v ∈ Λ ↔ A v ∈ L) (w : W) : w ∈ L ↔ A.symm w ∈ Λ := by
  rw [c,A.apply_symm_apply]

include r c in
omit [Fintype ι] [Fintype κ] in
theorem transport_flat {f : W → ℝ} (hf : FlatFunction P L f) :
    FlatFunction Q Λ (f ∘ A) := by
  refine ⟨hf.cont.comp A.continuous,?_,?_⟩
  · intro x z hz
    rw [Function.comp_apply,map_sub,hf.periodic _ _ ((c z).mp hz)]
    rfl
  intro k x
  refine group.generate (R := Q) (T := k.val)
    (P := fun U => f (A (U x)) = f (A x)) rfl ?_ k.property
  intro i U _ he
  change f (A ((Harmonic.generator Q i).val (U x))) = _
  rw [r.equiv_reflection,hf.weyl,he]

include r c in
theorem transport_eigen [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : W → ℝ} {t : ℝ} (hf : RadialEigen P L t f) :
    RadialEigen Q Λ t (f ∘ A) := by
  have h := r.transport_flat c ⟨hf.smooth.continuous,hf.periodic,hf.invariant⟩
  refine ⟨hf.smooth.comp A.contDiff,h.periodic,h.weyl,fun x hx => ?_⟩
  rw [r.operator hf.smooth,hf.equation _ (r.free hx)]
  rfl
end JacobiFrame.RootMatch
end
end PolarHeat
