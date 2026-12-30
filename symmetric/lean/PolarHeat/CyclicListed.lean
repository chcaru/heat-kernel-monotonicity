/-
Equality between the Cartan table's two-coset test and the intrinsic index-two condition.
-/
import PolarHeat.CyclicDegree
import PolarHeat.IrreducibleTable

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


omit [InnerProductSpace ℝ V] in
theorem double_index (lo : coroots e ≤ L) :
    DoubleCover L (coroots e) ↔ index e L = 2 := by
  let Q := pieces e L
  have zero (x : L) : Q.mkQ x = 0 ↔ x.val ∈ coroots e := Submodule.Quotient.mk_eq_zero Q
  have diff (z x : L) : Q.mkQ z = Q.mkQ x ↔ z.val-x.val ∈ coroots e := Submodule.Quotient.eq Q
  rw [index,Nat.card_eq_two_iff' (0 : L ⧸ Q)]
  constructor
  · rintro ⟨-,x,hx,hn,he⟩
    refine ⟨Q.mkQ ⟨x,hx⟩,mt (zero _).mp hn,fun y hy => ?_⟩
    obtain ⟨z,rfl⟩ := Q.mkQ_surjective y
    exact (diff z _).mpr ((he z z.2).resolve_left (mt (zero z).mpr hy))
  rintro ⟨y,hy,he⟩
  obtain ⟨x,rfl⟩ := Q.mkQ_surjective y
  refine ⟨lo,x,x.2,mt (zero x).mpr hy,fun z hz => ?_⟩
  exact or_iff_not_imp_left.mpr fun hn =>
    (diff ⟨z,hz⟩ x).mp (he _ (mt (zero ⟨z,hz⟩).mp hn))

theorem Family.listed (h : Family r m e R) (p : CentralForm R L) :
    (Cartan.a h).Listed L ↔ n = 4 ∧ index e L = 2 := by
  change (n = 4 ∧ DoubleCover L (corootSpan R)) ↔ _
  rw [h.lattice p.toSimple,double_index (h.model p).lo]

end
end PolarHeat.TypeA
