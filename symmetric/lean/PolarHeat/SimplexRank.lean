/-
A regular simplex frame determines the dimension, including the trace-zero relation.
-/
import PolarHeat.RawSimplex

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem simplex_rank {n : ℕ} {f : Fin (n+1) → V} (d : TypeA.Frame ρ f) :
    Module.finrank ℝ V = n := by
  let u : Fin n → V := fun i => TypeA.root ρ f i.succ 0
  have hl : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    have t := congrArg (fun z => ⟪z,f i.succ⟫) h
    simpa [sum_inner,real_inner_smul_left,u,d.root_value,(Fin.succ_ne_zero i).symm] using t
  have hv (i : Fin (n+1)) : f i - f 0 ∈ space u := by
    cases i using Fin.cases
    · simp
    rename_i j
    have hj := (space u).smul_mem ρ (space_mem u j)
    simpa only [u,TypeA.root,rescale,smul_inv_smul₀ d.pos.ne'] using hj
  have hv₀ : f 0 ∈ space u := by
    have h := (space u).sum_mem (t:=univ) (fun i _ => hv i)
    rw [sum_sub_distrib,show ∑ i, f i = 0 from d.all,zero_sub,Submodule.neg_mem_iff,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ] at h
    exact ((space u).smul_mem_iff d.size.ne').mp h
  have hs : ⊤ ≤ space u := by
    rw [← d.spans,space,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    simpa using (space u).add_mem (hv i) hv₀
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hl hs),Fintype.card_fin]

end
end PolarHeat.Dynkin
