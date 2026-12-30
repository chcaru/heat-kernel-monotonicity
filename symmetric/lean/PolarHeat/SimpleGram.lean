/-
Gram entries, multiplicities and reducedness for each simply laced path.
-/
import PolarHeat.BaseTypes

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n m l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Plain
variable (h : Plain R q n v) (f : Frame R q)
include h f

theorem equal (hi : i ≤ n) : ‖v i‖^2 = ‖v 0‖^2 ∧ mult R (v i) = mult R (v 0) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨hs,_,hm,_⟩ := f.pair_data (h.vertex i (by omega)).1.1 (h.vertex _ hi).1.1 (h.unit i hi)
    obtain ⟨hu,hv⟩ := ih (by omega)
    exact ⟨hs.symm.trans hu,hm.symm.trans hv⟩

theorem reduced (hn : 0 < n) (hi : i ≤ n) : (2:ℝ) • v i ∉ roots R := by
  cases i with
  | zero =>
    exact (f.pair_data (h.vertex 0 hi).1.1 (h.vertex 1 hn).1.1 (h.unit 0 hn)).2.2.2.1
  | succ i =>
    exact (f.pair_data (h.vertex i (by omega)).1.1 (h.vertex _ hi).1.1 (h.unit i hi)).2.2.2.2

theorem entry (hi : i < n) : 2 * ⟪v i,v (i+1)⟫ = -‖v 0‖^2 := by
  have e := (h.unit i hi).metric (f.ne (h.vertex i hi.le).1.1) (f.ne (h.vertex _ hi).1.1)
  rw [e.1,(h.equal f hi.le).1]

theorem gram (he : ‖v 0‖^2 = 2 * ρ) (hi : i ≤ n) (hj : j ≤ n) :
    ⟪v i,v j⟫ = if i = j then 2*ρ else if i+1=j ∨ j+1=i then -ρ else 0 := by
  split
  · subst j
    rw [real_inner_self_eq_norm_sq,(h.equal f hi).1,he]
  split
  · rename_i hn ha
    rcases ha with rfl|rfl
    · linarith [h.entry f (i := i) (by omega)]
    rw [real_inner_comm]
    linarith [h.entry f (i := j) (by omega)]
  rcases (show i+1 < j ∨ j+1 < i by omega) with ht|ht
  · exact h.skip _ _ ht hj
  rw [real_inner_comm]
  exact h.skip _ _ ht hi

end Plain

end
end PolarHeat.Dynkin
