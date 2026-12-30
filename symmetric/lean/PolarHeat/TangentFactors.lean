/-
A family of orthogonal summands resolving the tangent space separates every two distances.
-/
import PolarHeat.BinaryOrbit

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

structure Factors (A : ι → Submodule ℝ T) : Prop where
  full : (⨆ i, A i) = ⊤
  perp : ∀ i j, i ≠ j → A j ≤ (A i)ᗮ
  sum : ∀ i, M.Summand (A i)
  radial : ∀ i, Radial q (A i)

variable {q} [FiniteDimensional ℝ T] (m : q.Factors A)
include m

omit [Fintype ι] in
theorem Factors.dist_sum {a b : ι → T} (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∈ A i)
    (s : Finset ι) :
    dist (q.exp (∑ i ∈ s,a i)) (q.exp (∑ i ∈ s,b i)) ^ 2 =
      ∑ i ∈ s, dist (q.exp (a i)) (q.exp (b i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs (a : ι → T) (h : ∀ j, a j ∈ A j) :
        (∑ j ∈ s,a j) ∈ (A i)ᗮ :=
      Submodule.sum_mem _ (fun j hj => m.perp i j (by rintro rfl; contradiction) (h j))
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,
      (m.sum i).pythagoras q (m.radial i) (ha _) (hs _ ha) (hb _) (hs _ hb),ih]

omit [FiniteDimensional ℝ T] in
theorem Factors.resolve (v : T) : ∃ a : ι → T, (∀ i, a i ∈ A i) ∧ v = ∑ i,a i := by
  obtain ⟨f,hf,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp A v).mp (by rw [m.full]; trivial)
  exact ⟨f,hf,he.symm.trans (Finsupp.sum_fintype _ _ (by simp))⟩

end Orbit
end SymmetricPair
end
end PolarHeat
