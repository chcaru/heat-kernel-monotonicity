/-
For a dominant test point it suffices to compare with dominant period vectors.
-/
import PolarHeat.ExceptionalSet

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

namespace Frame
variable (f : Frame r a w) (p : Central r a L Q)
include f p

theorem ascent [FiniteDimensional ℝ V] [DiscreteTopology L]
    (hq : ∀ i,0 ≤ label r a q i) (hx : x ∈ L) :
    ∃ y ∈ L, ‖y‖^2 = ‖x‖^2 ∧ ⟪x,q⟫ ≤ ⟪y,q⟫ ∧ ∀ i,0 ≤ label r a y i := by
  let S : Set V := {y | y ∈ L ∧ ‖y‖^2 = ‖x‖^2 ∧ ⟪x,q⟫ ≤ ⟪y,q⟫}
  have hs : S.Finite := (finite_period_ball L 0 ‖x‖).subset fun y hy => by
    refine ⟨?_,hy.1⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy.2.1.le
  obtain ⟨y,hy,hm⟩ := hs.isCompact.exists_isMaxOn ⟨x,hx,rfl,le_rfl⟩
    (f := fun z => ⟪z,∑ i,w i⟫) (by fun_prop)
  refine ⟨y,hy.1,hy.2.1,hy.2.2,fun i => ?_⟩
  by_contra! he
  have hc : y - label r a y i • a i ∈ S := by
    refine ⟨L.sub_mem hy.1 ?_,?_,hy.2.2.trans ?_⟩
    · obtain ⟨b,hb⟩ := p.integer _ hy.1 i
      rw [hb,Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (p.sub (p.axis i))
    · rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,f.value,norm_smul,
        mul_pow,Real.norm_eq_abs,sq_abs,f.norm,hy.2.1]
      ring
    rw [inner_sub_left,real_inner_smul_left,f.value]
    linarith only [mul_nonpos_of_nonpos_of_nonneg he.le (mul_nonneg f.pos.le (hq i))]
  have ht : ⟪y-label r a y i • a i,∑ j,w j⟫ ≤ ⟪y,∑ j,w j⟫ := hm hc
  rw [inner_sub_left,real_inner_smul_left,f.weight_sum] at ht
  linarith [mul_neg_of_neg_of_pos he f.pos]

end Frame

end
end PolarHeat.Exceptional
