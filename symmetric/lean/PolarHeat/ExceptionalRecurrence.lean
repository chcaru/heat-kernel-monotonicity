/-
Fundamental coordinates transform by the column recurrence in §6. Its closure is exactly the Weyl orbit.
-/
import PolarHeat.ExceptionalOrbit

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

inductive Column (b : Fin n → ℝ) : (Fin n → ℝ) → Prop
  | start : Column b b
  | step {p} (hp : Column b p) (i : Fin n) :
      Column b (fun j => p j - p i * (cartan j i : ℝ))

theorem Diagram.column (g : Diagram r a) (x : V) (i : Fin n) :
    mark a (Harmonic.reflect (a i) x) = fun j => mark a x j - mark a x i * (cartan j i : ℝ) := by
  ext j
  rw [as_reflection g,reflection,mark,inner_sub_left,real_inner_smul_left,
    real_inner_comm (a j) (a i),g.gram,real_inner_comm x (a i),mark,mark]
  field_simp [g.pos.ne']

omit [Fintype ι] in
theorem Diagram.columns (g : Diagram r a) (h : Restricted r m a R)
    (x : V) (p : Fin n → ℝ) :
    Column (mark a x) p ↔ ∃ y ∈ orbit R x,mark a y = p := by
  constructor
  · intro hp
    induction hp with
    | start => exact ⟨x,orbit_self _ _,rfl⟩
    | step _ i ih =>
      obtain ⟨y,hy,rfl⟩ := ih
      exact ⟨_,orbit_step ⟨_,g.simple h i⟩ hy,g.column y i⟩
  rintro ⟨y,hy,rfl⟩
  apply g.closed h (P := fun v => Column (mark a x) (mark a v)) ?_ .start hy
  intro i v hv
  rw [g.column]
  exact hv.step i

end
end PolarHeat.Exceptional
