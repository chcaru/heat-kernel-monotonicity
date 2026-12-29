/-
Reconstruct the action on an eigenspace from heat symmetries on the underlying metric space.
-/
import PolarHeat.HeatInvariance

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {ev : X → E} {r : ℝ} {T : Translation X V}

def Translation.Action (T : Translation X V) :=
  ∀ x v y, T.move (x+v) y = T.move x (T.move v y)

def Translation.Smooth (T : Translation X V) (ev : X → E) :=
  ∀ y, DifferentiableAt ℝ (fun x => ev (T.move x y)) 0

variable [FiniteDimensional ℂ E]

theorem Dirichlet.orbit (d : Dirichlet μ ev r) (h : T.Action) (hs : T.Smooth ev)
    (he : ∀ v y z, inner ℂ (ev (T.move v y)) (ev (T.move v z)) = inner ℂ (ev y) (ev z)) :
    ∃ A : Orbit V E, A.Energy r ∧ ∀ v y, ev (T.move v y) = A.U v (ev y) := by
  choose U hu using fun v => gram_action (b := fun y => ev (T.move v y)) d.span (he v)
  have h0 (a : E) : U 0 a = a := by
    have hh : (U 0).toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext_on d.span (by rintro _ ⟨x,rfl⟩; exact (hu _ x).trans (by rw [T.origin]; rfl))
    exact LinearMap.congr_fun hh a
  have h1 (x v : V) (a : E) : U (x+v) a = U x (U v a) := by
    have hh : (U (x+v)).toLinearEquiv.toLinearMap =
        (U x).toLinearEquiv.toLinearMap.comp (U v).toLinearEquiv.toLinearMap := by
      apply LinearMap.ext_on d.span
      rintro _ ⟨y,rfl⟩
      change U (x+v) (ev y) = U x (U v (ev y))
      rw [hu,hu,hu,h x v y]
    exact LinearMap.congr_fun hh a
  have hd (a : E) : DifferentiableAt ℝ (fun x => U x a) 0 := by
    have ha : a ∈ Submodule.span ℂ (Set.range ev) := by simp [d.span]
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨y,rfl⟩ := ha
      simp only [hu]; exact hs y
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add]; exact hx.add hy
    | smul c x _ hx =>
      simp only [map_smul]; exact hx.const_smul _
  let A : Orbit V E := ⟨U,h0,h1,hd⟩
  have hp (v : V) (a : X) : ev (T.move v a) = A.U v (ev a) := (hu v a).symm
  exact ⟨A,d.action hp,hp⟩
end
end PolarHeat
