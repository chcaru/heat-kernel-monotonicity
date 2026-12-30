/-
Reduce an arbitrary ordered orthonormal frame by coordinate rotations using one spare direction.
-/
import PolarHeat.GivensPivot

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : CartanMatrix.System T (EuclideanSpace ℝ ι)}
    (g : ∀ {p q : ι}, p ≠ q → ∀ t, D.Word (givens p q t))
    {p : ι} {x : EuclideanSpace ℝ ι} {K : Set ι}
include g

theorem reduce_frame {κ : Type} (e : κ → ι) (hi : Function.Injective e)
    (j : ι) (hj : ∀ i, e i ≠ j)
    (v : κ → EuclideanSpace ℝ ι) (hn : ∀ i, ‖v i‖ = 1)
    (hv : ∀ i l, i ≠ l → ⟪v i,v l⟫ = 0) (s : Finset κ) :
    ∃ A, D.Word A ∧ ∀ i ∈ s, A (v i) = unit (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.one,by simp⟩
  | @insert i s h ih =>
    obtain ⟨A,ha,hf⟩ := ih
    let K := e '' (s : Set κ)
    have hp : e i ∉ K := by
      rintro ⟨k,hk,he⟩
      exact h (hi he ▸ hk)
    have hk : j ∉ K := by rintro ⟨k,_,he⟩;exact hj _ he
    have hx (a) (h' : a ∈ K) : A (v i) a = 0 := by
      obtain ⟨l,hl,rfl⟩ := h'
      rw [← unit_inner,← hf l hl,preserve_inner ha.mem,hv l i (ne_of_mem_of_not_mem hl h)]
    obtain ⟨B,hb,hs,he⟩ := fix_column g hp hx (by rw [preserve_norm ha.mem,hn]) hk (hj i)
    refine ⟨_,hb.mul ha,fun k hk => ?_⟩
    rw [mul_apply_eq_comp]
    rcases Finset.mem_insert.mp hk with rfl|h'
    · exact he
    rw [hf _ h',hs _ ⟨_,h',rfl⟩]

end ThreePlane
end
end PolarHeat
