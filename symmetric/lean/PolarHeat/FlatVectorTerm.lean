/-
First band of the canonical flat D torus in every rank at least five.
-/
import PolarHeat.EvenMirrors
import PolarHeat.FlatModeExpansion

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

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

theorem Chart.flat_term (h : Chart r f) (hn : 4 ≤ n) [DiscreteTopology (even f)]
    {K : ℝ → Flat (even f) → Flat (even f) → ℝ} (k : Canonical K) :
    ∃ (τ : Type) (D : Spectrum V τ), (∀ t, 0 < t → ∀ x y,
      K t (proj (even f) x) (proj (even f) y) = D.profile t (y-x)) ∧
      TypeA.Leading D (ClassicalType.minimum n r 0 0) (axesSum r f 1) := by
  haveI := h.full le_rfl
  obtain ⟨τ,D,law,p,hp⟩ := TypeA.flat_bands k
  have a : Weights r 0 0 f FlatLaw.emptyRoots := ⟨h,le_rfl,le_rfl,by
    intro g _
    simp [mass]⟩
  have hc : vectorPrice n 0 0 < halfPrice n 0 0 :=
    lt_of_not_ge fun hv => by have := fewer le_rfl le_rfl (by omega) (by intro;omega) hv;omega
  refine ⟨τ,D,hp,a.vector_term law hc ?_⟩
  intro A _ he
  apply h.paired
  intro i j _
  obtain ⟨h₁,h₂⟩ := h.even_allowed i j
  have ht {w : Mirror V} (hw : w.Allowed (even f)) :
      ∀ t, 0 < t → ∀ x, D.profile t (w.linear x) = D.profile t x := by
    intro t htx x
    obtain ⟨a,_,h₀⟩ := p.scale t htx
    rw [h₀]
    exact congrArg (a * ·) (hw.theta_eq _ _)
  constructor
  · intro x
    rw [he];exact D.layer_symmetry (ht h₁) _ _
  intro x
  rw [he];exact D.layer_symmetry (ht h₂) _ _

end
end PolarHeat.ClassicalType
