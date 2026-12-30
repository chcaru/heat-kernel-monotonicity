/-
Build the finite Riemannian metric product from exponential coordinates.
-/
import PolarHeat.TangentFactors
import PolarHeat.MetricProduct

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

variable {ι : Type} [Fintype ι] {A : ι → Submodule ℝ T}

def assemble (A : ι → Submodule ℝ T) (x : ∀ i, q.piece (A i)) : X :=
  q.exp (∑ i, q.lift (x i))

variable {q} [FiniteDimensional ℝ T] (m : q.Factors A)
include m

theorem Factors.distance (a b : ∀ i, q.piece (A i)) :
    dist (q.assemble A a) (q.assemble A b) ^ 2 = ∑ i, dist (a i) (b i) ^ 2 := by
  unfold assemble
  rw [m.dist_sum (fun i => q.lift_mem (a i)) (fun i => q.lift_mem (b i))]
  simp only [q.lift_eq]
  rfl

theorem Factors.apply {a : ι → T} (ha : ∀ i, a i ∈ A i) :
    q.assemble A (fun i => q.coord (ha i)) = q.exp (∑ i,a i) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold assemble
  rw [m.dist_sum (fun i => q.lift_mem (q.coord (ha i))) ha]
  simp [q.lift_eq,coord]

theorem Factors.bijective : Function.Bijective (q.assemble A) := by
  constructor
  · intro a b he
    have ht := m.distance a b
    rw [he,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
    funext i
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (dist (a j) (b j)))).mp ht.symm i (Finset.mem_univ _)))
  intro x
  obtain ⟨v,rfl,-⟩ := q.shortest x
  obtain ⟨a,ha,rfl⟩ := m.resolve v
  exact ⟨_,m.apply ha⟩

def Factors.metric (m : q.Factors A) : MetricProduct X (fun i => q.piece (A i)) where
  e := (Equiv.ofBijective _ m.bijective).symm
  pythagoras := by
    intro x y
    let f := Equiv.ofBijective _ m.bijective
    have h := m.distance (f.symm x) (f.symm y)
    rw [show q.assemble A (f.symm x) = x from f.apply_symm_apply _,
      show q.assemble A (f.symm y) = y from f.apply_symm_apply _] at h
    exact h

end Orbit
end SymmetricPair
end
end PolarHeat
