/-
Dominance argument on an arbitrary finite energy sublevel. Even invariant tests are constant on the nonzero bottom level.
-/
import PolarHeat.SimpleMotion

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


variable [FiniteDimensional ℝ V] [DiscreteTopology (lattice a)] [IsZLattice ℝ (lattice a)]
namespace Setup

variable (h : Setup T r m a R) (b : Motion a R)
include h b

theorem minimum_value {F : V → ℝ} (hf : Symmetric a F) (he : Function.Even F)
    (hx : integerOn (lattice a) x) (hn : x ≠ 0) (hd : energy R x ≤ least T r a R) :
    F x = F (fundamental T r a T.first) := by
  let S := {v | integerOn (lattice a) v ∧ energy R v ≤ least T r a R ∧ v ≠ 0 ∧ F v = F x}
  have hs : S.Finite := (finite_sublevel R (lattice a) (least T r a R)).subset
    (fun _ hv => ⟨hv.1,hv.2.1⟩)
  obtain ⟨v,hv,hm⟩ := hs.isCompact.exists_isMaxOn ⟨x,hx,hd,hn,rfl⟩
    (f := fun y => ⟪y,∑ i,weights T a i⟫) (by fun_prop)
  have hp (i) : 0 ≤ mark a v i := by
    have hw : Harmonic.reflect (a i) v ∈ S := by
      refine ⟨b.dual _ hv.1 i,(b.cost _ i).trans_le hv.2.1,?_,(hf _ i).trans hv.2.2.2⟩
      exact (map_ne_zero_iff _ (Harmonic.reflect (a i)).injective).mpr hv.2.2.1
    have hh : ⟪Harmonic.reflect (a i) v,∑ j,weights T a j⟫ ≤ ⟪v,∑ j,weights T a j⟫ := hm hw
    rw [as_reflection h.diag,reflection,inner_sub_left,real_inner_smul_left,h.base.weight_sum,
      div_mul_cancel₀ _ h.diag.pos.ne',real_inner_comm v] at hh
    unfold mark
    linarith
  have ht (l) (hl : l ∈ T.waves) :
      F (frequency r a T.δ l) = F (fundamental T r a T.first) :=
    propagate (P := fun z => F z = F (fundamental T r a T.first)) h.diag h.table.orbits rfl
      (fun _ h₁ i => (hf _ i).trans h₁) hl
  rw [← hv.2.2.2]
  rcases h.dominant hv.1 hv.2.2.1 hp hv.2.1 with h₁|h₁
  · rw [h₁]
  have hb := ht _ h.min.second
  rw [frequency_neg,frequency_initial,he] at hb
  exact (congrArg F h₁).trans hb

theorem attained : Attained (lattice a) R (least T r a R) := by
  refine ⟨fun v hv hn => ?_,_,h.base.dual_int T.first,h.base.dual_nonzero T.first,rfl⟩
  exact le_of_not_gt fun hl => hl.ne
    (h.minimum_value b b.cost (energy_even R) hv hn hl.le)

end Setup
end
end PolarHeat.Exceptional
