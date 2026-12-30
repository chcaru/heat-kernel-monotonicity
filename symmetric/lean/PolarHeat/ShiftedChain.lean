/-
Place the path by a translation, without changing its consecutive differences.
-/
import PolarHeat.DifferenceMass

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

def Shifted (v : ℕ → V) (x : V) (i : Fin (n+2)) := x + partials v i.val

omit [InnerProductSpace ℝ V] in
theorem shifted_diff (x : V) (v : ℕ → V) (i : ℕ) (hi : i+1 < n+2) :
    Shifted (n := n) v x ⟨i+1,hi⟩ - Shifted (n := n) v x ⟨i,by omega⟩ = v i := by
  unfold Shifted
  dsimp only
  rw [partials,partials,sum_range_succ]
  abel

namespace Plain
variable (h : Plain R q n v) (f : Frame R q)

include h f in
theorem steps {t : ℝ} (g : Equiaxial ρ t (Shifted (n := n) v x)) :
    Steps R ρ t (mult R (v 0)) (Shifted (n := n) v x) :=
  ⟨g,fun k hk => by rw [shifted_diff]; exact (h.equal f (i := k) (by omega)).2⟩

theorem in_space (x : V) (hi : i ≤ n) : v i ∈ space (Shifted (n := n) v x) := by
  have ht : i+1 < n+2 := by omega
  rw [← shifted_diff (n := n) x v i ht]
  exact (space _).sub_mem (space_mem _ _) (space_mem _ _)

include f in
theorem all_space (x : V) (ht : Exhausts R q n v) : space (Shifted (n := n) v x) = ⊤ := by
  apply top_unique
  rw [← f.span,Submodule.span_le]
  intro y hy
  obtain ⟨i,hi,rfl⟩ := ht y hy
  exact in_space x hi

include h f in
theorem simplex (he : ‖v 0‖^2 = 2*ρ) :
    ∃ x, Simplex ρ (Shifted (n := n) v x) := by
  let p : Fin (n+2) → V := fun i => partials v i.val
  have ht : Shifted (n := n) v (-center p) = centered p := by
    funext i
    exact (add_comm ..).trans (sub_eq_add_neg _ _).symm
  exact ⟨_,ht.symm ▸ h.centered_gram f he⟩

end Plain

end
end PolarHeat.Dynkin
