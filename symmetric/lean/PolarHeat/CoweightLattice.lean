/-
Intrinsic coweight lattice, intermediate lattices and the dual expansion.
-/
import PolarHeat.CoweightBasis

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

/-- The full coweight lattice, defined without choosing a chamber or a global form. -/
def coweights (R : ι → Factor V) : Submodule ℤ V where
  carrier := {x | ∀ i, ∃ k : ℤ, ⟪x,(R i).a⟫ = k}
  zero_mem' := fun i => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨n,hn⟩ := hx i
    obtain ⟨m,hm⟩ := hy i
    exact ⟨n+m,by rw [inner_add_left,hn,hm,Int.cast_add]⟩
  smul_mem' := by
    intro n x hx i
    obtain ⟨m,hm⟩ := hx i
    exact ⟨n*m,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hm,Int.cast_mul]⟩

lemma pairing (hx : x ∈ coweights R) (ha : a ∈ roots R) : ∃ k : ℤ, ⟪x,a⟫ = k := by
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact hx i
  obtain ⟨n,hn⟩ := hx i
  exact ⟨-n,by rw [inner_neg_right,hn,Int.cast_neg]⟩

lemma included (p : CentralForm R L) : L ≤ coweights R := by
  intro x hx i
  rw [real_inner_comm]
  exact p.upper i _ hx

variable [Fintype ι]

lemma central (f : Arrangement R) : CentralForm R (coweights R) := by
  refine ⟨f.toSimple,f.nz,coroot_le.mpr ?_,?_⟩
  · intro i j
    rw [real_inner_comm]
    exact f.integral _ ⟨i,Or.inl rfl⟩ _ ⟨j,Or.inl rfl⟩
  intro i x hx
  rw [real_inner_comm]
  exact hx i

lemma intermediate (f : Arrangement R) :
    CentralForm R L ↔ corootSpan R ≤ L ∧ L ≤ coweights R := by
  refine ⟨fun p => ⟨p.lower,included p⟩,fun h => ⟨f.toSimple,f.nz,h.1,?_⟩⟩
  exact fun i x hx => (central f).upper i x (h.2 hx)

lemma simply (f : Arrangement R) : CentralForm R (corootSpan R) :=
  (intermediate f).mpr ⟨le_rfl,(central f).lower⟩

variable [FiniteDimensional ℝ V]

lemma omega_mem (f : Dynkin.Frame R q) (i : Vertex R q) : omega f i ∈ coweights R := by
  intro j
  rcases f.sign (show (R j).a ∈ roots R from ⟨j,Or.inl rfl⟩) with h|h
  · obtain ⟨n,hn⟩ := coordinate f (positive h) i
    exact ⟨n,by rw [omega_pair,hn,Int.cast_natCast]⟩
  obtain ⟨n,hn⟩ := coordinate f (positive h) i
  rw [map_neg] at hn
  exact ⟨-(n:ℤ),by rw [omega_pair,Int.cast_neg,Int.cast_natCast,← hn,neg_neg]⟩

theorem dual_expansion (f : Dynkin.Frame R q) (x : V) :
    ∑ i : Vertex R q, ⟪x,i.val⟫ • omega f i = x := by
  classical
  apply ext_inner_right ℝ
  intro y
  conv_rhs => rhs; rw [← (basis f).sum_repr y]
  rw [sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,omega_pair,Module.Basis.coord_apply,real_inner_smul_right,
    basis_apply,mul_comm]

end Alcove

end
end PolarHeat.Harmonic
