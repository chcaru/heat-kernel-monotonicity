/-
Each densely defined dissipative operator admits a norm-bounded weak evolution on its dual.
-/
import PolarHeat.BoundedWeakTest

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

structure Evolution {D : Submodule ℝ V} (G : D →ₗ[ℝ] V)
    (l : StrongDual ℝ V) (A : ℝ → StrongDual ℝ V) : Prop where
  initial : A 0 = l
  bound : ∀ t, ‖A t‖ ≤ ‖l‖
  weak : ∀ v, ContinuousOn (fun s => A s v) (Set.Ici 0)
  derivative : ∀ {t}, 0 < t → ∀ u : D, HasDerivAt (fun s => A s u.val) (A t (G u)) t

theorem Dissipative.evolves (q : Dissipative G) (d : Dense (D : Set V)) (l : StrongDual ℝ V) :
    ∃ A, Evolution G l A := by
  obtain ⟨a⟩ := q.scheme l
  obtain ⟨A,b⟩ := a.limit
  exact ⟨A,b.initial,b.bound,b.continuous d,fun {_} ht u =>
    (b.derivative d ht.le u).hasDerivAt (Ici_mem_nhds ht)⟩

end
end PolarHeat.Riemann.Diffusion
