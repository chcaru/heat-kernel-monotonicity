/-
Finiteness in the dual at bounded energy and reflection across any coroot wall.
-/
import PolarHeat.MinimalPolynomial
import PolarHeat.FlatNecessity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable {e : ℝ}

omit [Fintype ι] in
lemma stable (q : CentralForm R L) (i : ι) (hv : integerOn L v) :
    integerOn L (reflect (R i).a v) := by
  intro z hz
  obtain ⟨k,hk⟩ := hv z hz
  obtain ⟨m,hm⟩ := q.upper i z hz
  obtain ⟨j,hj⟩ := hv _ (coroot_le.mp q.lower i)
  exact ⟨k-j*m,by rw [reflect_eq,inner_sub_left,real_inner_smul_left,height,hk,hm,hj,
    Int.cast_sub,Int.cast_mul]⟩

lemma stable_neg (hv : integerOn L v) : integerOn L (-v) := by
  intro z hz
  obtain ⟨n,hn⟩ := hv _ hz
  exact ⟨-n,by rw [inner_neg_left,hn,Int.cast_neg]⟩

lemma wave_periods (hv : integerOn L v) : Periodic L (wave v) := by
  intro x z hz
  obtain ⟨k,hk⟩ := hv z hz
  rw [wave,wave,inner_sub_right,hk,mul_sub,mul_comm (2*π) (k:ℝ),Real.cos_sub_int_mul_two_pi]

open Module

variable [FiniteDimensional ℝ V]

lemma dual_member {n : ℕ} (b : Basis (Fin n) ℝ V) (hv : integerOn (periods b) v) :
    ∃ m, v = frequency b m := by
  choose m hm using fun i => hv (b i) (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨m,(InnerProductSpace.toDual ℝ V).injective ?_⟩
  have e : (InnerProductSpace.toDual ℝ V v).toLinearMap =
      (InnerProductSpace.toDual ℝ V (frequency b m)).toLinearMap := by
    refine b.ext fun i => ?_
    change ⟪v,b i⟫ = ⟪frequency b m,b i⟫
    simp [hm,frequency_inner,Finsupp.single_apply]
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun e x

lemma finite_sublevel (R : ι → Factor V) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : ℝ) : {v | integerOn L v ∧ energy R v ≤ e}.Finite := by
  obtain ⟨d,b,rfl⟩ := basis_of_periods L
  refine ((eig_finite b (4*π^2*e)).image (frequency b)).subset ?_
  rintro v ⟨hv,he⟩
  obtain ⟨m,rfl⟩ := dual_member b hv
  exact ⟨m,mul_le_mul_of_nonneg_left ((energy_le R _).trans he) (by positivity),rfl⟩
end
end PolarHeat.Harmonic
