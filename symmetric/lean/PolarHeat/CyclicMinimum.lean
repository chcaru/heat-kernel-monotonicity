/-
Every degree, flat multiplicity at d = 1, and exact attainment for each row of the table.
-/
import PolarHeat.SmallDegreeMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

namespace Weights
variable (h : Weights r m e R)
include h

variable (lo : coroots e ≤ L) (hi : L ≤ weights e)
include lo hi

theorem low_attained (hs : SmallDegree n (index e L)) : Attained L R (single n r m (index e L)) := by
  obtain ⟨hp,hn⟩ := hs.shift h.rank
  let b : Fin n := ⟨index e L,by omega⟩
  refine ⟨fun _ hx hx' => (h.low lo hi hs hx hx').1,omega r e (Iio b),?_⟩
  exact h.one_info lo hi hs ⟨Iio b,Fin.card_Iio b,.inl rfl⟩

theorem high (hs : LargeDegree n (index e L)) (hm : 0 < m)
    (hx : integerOn L x) (hn : x ≠ 0) :
    highest n r m ≤ energy R x ∧ (energy R x = highest n r m → Pair r e x) := by
  rcases h.alternatives (fun _ hz => hx _ (lo hz)) hn with ⟨s,hp,hu,rfl⟩|hl
  · rw [h.cost]
    have he := (h.frequency lo hi).mp hx
    have ha := h.index_dvd lo hi
    obtain ⟨h₁,h₂⟩ := edge_range hp hu ha he
    have hh := (hs.less (by omega) h.pos hm).trans_le (best_single h.pos h.mult hp hu ha he).1
    exact ⟨hh.le,fun hw => (hh.ne' hw).elim⟩
  exact hl

theorem high_attained (hs : LargeDegree n (index e L)) (hm : 0 < m) :
    Attained L R (highest n r m) := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by have := h.rank; omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin n)
  exact ⟨fun _ hx hx' => (h.high lo hi hs hm hx hx').1,_,h.root_info hi hij⟩

end Weights
end
end PolarHeat.TypeA
