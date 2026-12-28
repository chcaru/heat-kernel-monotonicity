/-
Explicit mutually inverse smooth ambient coordinates for the group and a critical submanifold.
-/
import ClassicalGroups.LocalForm

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

def Straightens (P : group T) (S : Set (group T)) (L : Submodule ℝ (Op E)) : Prop :=
  L ≤ T.lie ∧ IsClosed (L : Set (Op E)) ∧
    ∃ (U V : Set (Op E)) (u v : Op E → Op E), IsOpen U ∧ IsOpen V ∧
      rep P ∈ U ∧ (0:Op E) ∈ V ∧ u (rep P) = 0 ∧
      (∀ A ∈ U, ContDiffAt ℝ ⊤ u A ∧ u A ∈ V ∧ v (u A) = A ∧
        (A ∈ Set.range (rep (T := T)) ↔ u A ∈ T.lie) ∧
        (A ∈ rep '' S ↔ u A ∈ L)) ∧
      (∀ X ∈ V, ContDiffAt ℝ ⊤ v X ∧ v X ∈ U ∧ u (v X) = X)

theorem involution_chart (hp : P * P = 1) :
    Straightens P {Q | Q * Q = 1} (offSpace P) := by
  let u := fun A : Op E => cay (rep P * A)
  let v := fun X : Op E => rep P * cay X
  refine ⟨fun _ h => h.1,off_closed P,{A | Domain (rep P * A)},{X | Domain X},u,v,
    domain_open.preimage (continuous_const.mul continuous_id),domain_open,
    show Domain (rep P * rep P) by rw [rep_square hp]; exact domain_one,
    domain_zero,by simp only [u,rep_square hp,cay_one],?_,?_⟩
  · intro A ha
    change Domain (rep P * A) at ha
    have he : v (u A) = A := by
      rw [show v (u A) = rep P * cay (cay (rep P * A)) from rfl,ha.inv,
        ← mul_assoc,rep_square hp,one_mul]
    have hr : A ∈ Set.range (rep (T := T)) ↔ u A ∈ T.lie := by
      constructor
      · rintro ⟨Q,rfl⟩
        exact ha.lie (Set.mem_range_self (P * Q))
      · intro h
        obtain ⟨Q,e⟩ := ha.image.group_mem h
        exact ⟨P*Q,by rw [rep_mul,e]; exact he⟩
    refine ⟨ha.smooth.comp A (contDiffAt_const.mul contDiffAt_id),ha.image,he,hr,?_⟩
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      have hh := hr.mp (Set.mem_range_self Q)
      refine ⟨hh,(ha.image.straighten hp hh).mp ?_⟩
      change v (u (rep Q)) * v (u (rep Q)) = 1
      rw [he,← rep_mul,show Q * Q = 1 from hQ,rep_one]
    · intro h
      obtain ⟨Q,rfl⟩ := hr.mpr h.1
      have hh := (ha.image.straighten hp h.1).mpr h.2
      change v (u (rep Q)) * v (u (rep Q)) = 1 at hh
      rw [he,← rep_mul,← rep_one (T := T)] at hh
      exact ⟨Q,rep_injective hh,rfl⟩
  intro X hx
  change Domain X at hx
  refine ⟨contDiffAt_const.mul hx.smooth,?_,?_⟩
  · change Domain (rep P * (rep P * cay X))
    rw [← mul_assoc,rep_square hp,one_mul]
    exact hx.image
  · simp only [u,v,← mul_assoc,rep_square hp,one_mul,hx.inv]
end Polar
end
end HeatKernel.ClassicalGroups
