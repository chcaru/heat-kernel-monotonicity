/-
The F4 Cartan entry from the signed labels of an orthogonal frame.
-/
import PolarHeat.FourAxes
import PolarHeat.LineCoordinates

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4
variable {A A' C D' : V}

theorem entry (s : SquareAxes ρ A A' C D') (f : Frame R q)
    (hl : ∀ x, x ∈ base R q ↔ x = A-A'-C-D' ∨ x = (2:ℝ) • D' ∨ x = C-D' ∨ x = A'-C) :
    Nonempty (Cartan R) := by
  have m : Model R q ρ metric ![A,A',C,D'] simples := by
    refine ⟨s.basis,f,?_⟩
    intro x
    simp [simples,hl,four,sub_eq_add_neg]
  have ht : space ![A,A',C,D'] = ⊤ := by
    apply top_unique
    rw [← f.span,Submodule.span_le]
    intro x hx
    obtain ⟨α,_,rfl⟩ := (m.labels _).mp hx
    apply Submodule.sum_mem
    intro i _
    exact (space _).smul_mem _ (space_mem _ i)
  obtain ⟨a,b,ha,hb,hg⟩ := weights m
  refine ⟨.four (s := a) (l := b)
    ⟨chart (n := 3) s.pos s.size s.basis.ortho ht,ha,hb,?_⟩⟩
  intro g he
  simp only [recover s.pos]
  exact hg _ he

end F4

end Grid

end
end PolarHeat.Dynkin
