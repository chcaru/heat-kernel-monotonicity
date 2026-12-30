/-
Group averaging identifies a real cosine packet with the real parts of orbit sums.
-/
import PolarHeat.ExponentialOrbits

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

variable [Fintype (group R)] {g h : V → ℝ}

lemma orbit_real (R : ι → Factor V) [Fintype (group R)] (v x : V) :
    (orbitSum R v x).re = ((orbitSet R v).card : ℝ) * average R v (fun u => wave u x) := by
  simp only [orbitSum,Finset.sum_apply,Complex.re_sum,exp_re,tone,sub_zero,distinct_average,wave]

lemma average_pm (h : v ∈ orbit R u ∨ v ∈ orbit R (-u)) (x : V) :
    average R v (fun y => wave y x) = average R u (fun y => wave y x) := by
  rcases h with h|h
  · rw [average_orbit h]
  rw [average_orbit h]
  simp [average_apply,wave]

namespace Packet

variable {A : Packet V}

omit [Fintype (group R)] in
lemma symmetric_all (h : A.Symmetric R) (k : group R) (x : V) : A.poly (k.val x) = A.poly x :=
  group.generate (P := fun U => A.poly (U x) = A.poly x) rfl
    (fun i U _ ih => (h i (U x)).trans ih) k.property

set_option maxHeartbeats 600000 in
lemma averaged (h : A.Symmetric R) (x : V) :
    A.poly x = A.weight (fun u => average R u (fun v => wave v x)) := by
  have hh (k : group R) (u : V) : wave (k.val u) x = wave u (k.val.symm x) := by
    rw [wave,wave,k.val.inner_map_eq_flip]
  have he (k : group R) : ∑ u ∈ A.S, A.c u * wave u (k.val.symm x) = A.poly x :=
    symmetric_all h k⁻¹ x
  conv => rhs; simp only [weight,average_apply,hh,mul_left_comm (A.c _),mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,he]
  exact (average_const (R := R) x (A.poly x)).symm

end Packet

end
end PolarHeat.Harmonic
