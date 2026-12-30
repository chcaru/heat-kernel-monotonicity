/-
Exact radial derivative and strict sign, with no divisibility case omitted.
-/
import PolarHeat.BlockGradient

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable (g : Sizes n d k)
include g

lemma Sizes.radial_sum : ∑ i : Fin n, sign k i * values d k i = (k:ℝ)*p d := by
  have he (i : Fin n) : sign k i * values d k i =
      (if i.val < k then 2*b d-p d else 0) - (if i.val < 2*k then b d-p d else 0) := by
    rw [sign,values]
    split_ifs <;> first | omega | ring
  have hn := g.lower
  simp only [he,sum_sub_distrib]
  rw [← full,cut _ le_rfl,cut _ le_rfl,min_eq_right (show k ≤ n by omega),
    min_eq_right (show 2*k ≤ n by omega),Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem Sizes.radial (h : Frame r e) :
    HasDerivAt (fun t : ℝ => ‖elementary r e 1 (t • assemble e (values d k))‖^2)
      (4*π*amplitude n d k * sin (π*p d) * (k*p d)) 1 := by
  let x := assemble e (values d k)
  have hg := g.gradient h x
  simp only [x,h.coordinates g.center,g.radial_sum] at hg
  have ht := hg.scomp_of_eq 1 ((hasDerivAt_id' (1:ℝ)).sub_const 1) (by simp)
  simpa [Function.comp_def,sub_smul] using ht

theorem Sizes.positive_derivative : 0 < 4*π*amplitude n d k * sin (π*p d) * (k*p d) := by
  have he := g.positive_amp
  have hp := g.small.1
  have hk := g.positive
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp) (by nlinarith [g.small.2,pi_pos])
  positivity

end Blocks
end
end PolarHeat.TypeA
