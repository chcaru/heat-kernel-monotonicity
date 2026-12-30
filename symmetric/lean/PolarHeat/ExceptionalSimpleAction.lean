/-
The listed simple reflections suffice for invariance under the entire Weyl group.
-/
import PolarHeat.ExceptionalBand
import PolarHeat.WeylRepresentatives
import PolarHeat.WeylConjugacy

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Diagram
variable (g : Diagram r a) (h : Restricted r m a R)
include g h

omit [Fintype ι] in
theorem simple (i : Fin n) : Harmonic.reflect (a i) ∈ group R :=
  g.on_axis h (P := fun f => f ∈ group R) (fun j => (Harmonic.generator R j).property) i

omit [Fintype ι] in
theorem closed {P : V → Prop}
    (hp : ∀ i v, P v → P (Harmonic.reflect (a i) v))
    (hx : P x) (hy : y ∈ orbit R x) : P y := by
  have he (i : Fin n) (l : Row n) (hl : Reach (vertex i) l) :
      ∀ v, P v → P (Harmonic.reflect (combine a l) v) := by
    induction hl with
    | start => rw [vertex_value]; exact hp i
    | @step l _ j ih =>
      rw [← g.reflect,← as_reflection g]
      intro v hv
      let U := Harmonic.reflect (a j)
      have hr := congrArg (fun W : V ≃ₗᵢ[ℝ] V => W (U v)) (refl_conjugate U (combine a l))
      change Harmonic.reflect (U _) (U (U v)) = U (Harmonic.reflect _ (U v)) at hr
      rw [show U (U v) = v from congrArg (fun W : V ≃ₗᵢ[ℝ] V => W v) (refl_square _)] at hr
      rw [hr]
      exact hp _ _ (ih _ (hp j _ hv))
  obtain ⟨k,rfl⟩ := hy
  refine group.generate (P := fun U => P (U x)) hx ?_ k.property
  intro j U _ hu
  obtain ⟨i,l,hl,heq⟩ := (h.indices (R j).a).mp ⟨j,.inl rfl⟩
  have hf := he i l hl _ hu
  have hm : Harmonic.reflect (r • (R j).a) = Harmonic.reflect (R j).a := by
    unfold Harmonic.reflect Mirror.linear
    simp only [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr g.pos.ne')]
  rw [heq,hm] at hf
  exact hf

end Diagram

end
end PolarHeat.Exceptional
