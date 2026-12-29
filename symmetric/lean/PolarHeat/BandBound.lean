/-
Every active frequency obeys the full restricted-root energy bound, including in a tied level.
-/
import PolarHeat.TriangularOperator

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


variable [FiniteDimensional ℝ V] {A} {e : ℝ}

omit [FiniteDimensional ℝ V] in
lemma lower_bound (R : ι → Factor V) (u : V) {g : V → ℝ} (h : ∀ w, 0 ≤ g w) :
    energy R u * g u ≤ action R u g := by
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  exact fun i _ => mul_nonneg (mul_nonneg (R i).nonneg (abs_nonneg _)) (sum_nonneg fun _ _ => h _)

theorem Eigen.bound (q : CentralForm R L) (h : Eigen L R e A) (hv : v ∈ A.S) :
    energy R v ≤ e := by
  have he : A.weight (fun u => energy R u * pairAt v u) =
      energy R v * A.weight (pairAt v) := by
    rw [← A.scale]
    apply A.weight_congr
    intro u _
    by_cases hh : v = u ∨ v = -u
    · rcases hh with rfl|rfl
      · rfl
      rw [energy_even R u]
    simp [pairAt,(not_or.mp hh).1,(not_or.mp hh).2]
  have hp : 0 < A.weight (pairAt v) := by rw [A.value];exact mul_pos two_pos (A.pos _ hv)
  apply le_of_mul_le_mul_right _ hp
  rw [← he,← h.test q (pair_even v)]
  exact sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (lower_bound R u (pair_nonneg v)) (A.nonneg u)

theorem Eigen.constant (q : CentralForm R L) (h : Eigen L R e A)
    (he : ∀ v, integerOn L v → v ≠ 0 → e < energy R v) (x : V) :
    A.poly x = A.poly 0 := by
  refine A.weight_congr fun v hv => ?_
  have hz : v = 0 :=
    by_contra fun hn => (he v (A.integrality h.periodic hv) hn).not_ge (h.bound q hv)
  simp [hz,wave]

theorem Eigen.frequency (q : CentralForm R L) (h : Eigen L R e A)
    (he : ∀ v, integerOn L v → v ≠ 0 → e ≤ energy R v)
    (hv : v ∈ A.S) (hn : v ≠ 0) : energy R v = e :=
  le_antisymm (h.bound q hv) (he _ (A.integrality h.periodic hv) hn)

end Packet
end
end PolarHeat.Harmonic
