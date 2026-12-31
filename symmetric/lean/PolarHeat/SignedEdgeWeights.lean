/-
A third axis identifies the two kinds of signed pairs even when the axes are absent.
-/
import PolarHeat.SignedSupportPattern

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Signed
variable {n : ℕ} {b : Fin (n+1) → V} {s l M : ℝ}

theorem Pattern.weights (d : Pattern (roots R) b) (h : System R)
    (e : Equiaxial ρ 0 b) (hs : space b = ⊤) :
    ∃ M, 0 < M ∧ Data R ρ (mult R (b 0)) (mult R ((2:ℝ) • b 0)) M b := by
  have hn := d.rank
  let j : Fin (n+1) := ⟨1,by omega⟩
  have hj : 0 ≠ j := by simp [j]
  have u := e.edges h.toArrangement d.edges hj
  have hm := h.active.mpr (d.edges _ _ hj)
  refine ⟨_,hm,?_⟩
  by_cases ha : n ≤ 2
  · rcases d.small ha with hc|hc
    · exact u.from_axis h hm hs d.all hj one_ne_zero (by simpa using hc)
    exact u.from_axis h hm hs d.all hj two_ne_zero hc
  let k : Fin (n+1) := ⟨2,by omega⟩
  have hk : 0 ≠ k := by simp [k]
  have hjk : j ≠ k := by simp [j,k]
  refine u.data h hm hs d.all hj ?_
  have he := h.invariant (d.sums _ _ hk) (b j - b k)
  rw [map_sub,e.exchange hk,e.exchange hk,if_neg (not_or.mpr ⟨hj.symm,hjk⟩),
    if_pos (Or.inr rfl),Equiv.swap_apply_right,sub_neg_eq_add,add_comm] at he
  exact he.trans (u.all h hm hjk)

end Signed
end
end PolarHeat.Dynkin
