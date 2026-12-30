/-
Rank parity and the two cosets of a proper half-integral extension.
-/
import PolarHeat.SignedDuality

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

def extension (f : Fin (n+1) → V) := even f ⊔ Submodule.span ℤ {halfSum f}

lemma Chart.twice_iff (h : Chart r f) :
    (2:ℤ) • halfSum f ∈ even f ↔ Even (n+1) := by
  have e : (2:ℤ) • halfSum f = ∑ i, f i := by
    rw [two_smul,halfSum,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  rw [e,h.even_iff,and_iff_right ((cube f).sum_mem fun i _ => unit_mem _ _)]
  have t (i) : entry r f (∑ j, f j) i = 1 := by simp [entry,inner_sum,h.dual]
  simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  constructor
  · rintro ⟨a,ha⟩
    have he : ((n+1:ℕ):ℤ) = 2*a := by exact_mod_cast ha
    exact Nat.even_iff.mpr (by omega)
  rintro ⟨k,hk⟩
  exact ⟨k,by rw [hk];push_cast;ring⟩

lemma Chart.two_cosets (h : Chart r f) (he : Even (n+1)) :
    x ∈ extension f ↔ x ∈ even f ∨ x - halfSum f ∈ even f := by
  refine ⟨parity (h.twice_iff.mpr he),?_⟩
  rintro (hx|hx)
  · exact Submodule.mem_sup_left hx
  exact Submodule.mem_sup.mpr ⟨_,hx,halfSum f,Submodule.subset_span rfl,sub_add_cancel ..⟩

lemma Chart.proper_extension (h : Chart r f) (he : Even (n+1)) :
    even f < extension f ∧ ¬ extension f ≤ cube f ∧ ¬ cube f ≤ extension f ∧
      extension f < half f := by
  have hh : halfSum f ∈ extension f := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hn : ¬cube f ≤ extension f := by
    intro ha
    have hi := (h.two_cosets he).mp (ha (unit_mem f 0))
    exact h.halfSum_out (by
      simpa using (cube f).sub_mem (unit_mem f 0) (even_le _ (hi.resolve_left (h.unit_out _))))
  refine ⟨lt_of_le_not_ge le_sup_left (fun a => h.halfSum_out (even_le _ (a hh))),
    fun a => h.halfSum_out (a hh),hn,lt_of_le_not_ge ?_ (fun a => hn ((cube_le _).trans a))⟩
  exact sup_le_sup (even_le _) le_rfl

lemma Chart.proper_even (h : Chart r f) (hn : ¬cube f ≤ extension f) : Even (n+1) := by
  apply h.twice_iff.mp
  have hp : (2:ℤ) • halfSum f ∈ extension f ⊓ cube f := by
    refine ⟨(extension f).smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl)),?_⟩
    rw [two_smul,halfSum,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
    exact (cube f).sum_mem fun i _ => unit_mem _ _
  rw [(integral_options (le_inf (show even f ≤ extension f from le_sup_left) (even_le f)) (show extension f ⊓ cube f ≤ cube f
    from inf_le_right)).resolve_right fun e => hn (e.symm.trans_le inf_le_left)] at hp
  exact hp

end
end PolarHeat.ClassicalType
