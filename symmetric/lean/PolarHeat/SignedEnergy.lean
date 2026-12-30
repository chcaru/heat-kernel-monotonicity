/-
Exact cost on an arbitrary frame, including short, long, reduced and flat cases.
-/
import PolarHeat.SignedForms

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

structure Dispersion (r s l m : ℝ) (f : Fin (n+1) → V) (R : ι → Factor V) : Prop
    extends Chart r f where
  short : 0 ≤ s
  long : 0 ≤ l
  middle : 0 ≤ m
  rows : Rows R (rescale r ∘ f) s l m

lemma Family.dispersion (h : Family r s l m f R) : Dispersion r s l m f R :=
  ⟨h.toChart,h.short,h.long,h.middle.le,h.rows⟩

lemma Weights.dispersion (h : Weights r m s f R) : Dispersion r s 0 m f R :=
  ⟨h.toChart,h.short,le_rfl,h.middle,h.rows⟩

namespace Dispersion
variable (h : Dispersion r s l m f R)
include h

lemma formula (x : V) : r * energy R x = price m (s+2*l) (magnitude f x) := by
  have h₀ : r * ‖x‖^2 = ∑ i, magnitude f x i ^2 := by
    rw [h.squares]
    simp_rw [magnitude,sq_abs,real_inner_comm _ x,h.value,mul_pow,← mul_sum]
    ring
  have hw (i) : r*|⟪x,(rescale r ∘ f) i⟫| = magnitude f x i := by
    rw [Function.comp_apply,rescale,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr h.positive),
      mul_inv_cancel_left₀ h.positive.ne',magnitude]
  have hp (i j) : r * (if i = j then 0 else PDE.pair (fun a => |⟪x,a⟫|) ((rescale r ∘ f) i)
      ((rescale r ∘ f) j)) = 2 * (if i = j then 0 else max (magnitude f x i) (magnitude f x j)) := by
    split
    · simp
    rw [PDE.pair,inner_sub_right,inner_add_right,abs_pair,mul_left_comm,mul_max_of_nonneg
      _ _ h.positive.le,hw,hw]
  have ht := h.rows (fun a => |⟪x,a⟫|) (fun x => by simp)
  rw [split_energy,linearCost,ht,mul_add,h₀,price]
  have hd (i) : r * |⟪x,(2:ℝ) • (rescale r ∘ f) i⟫| = 2 * magnitude f x i := by
    rw [real_inner_smul_right,abs_mul,abs_of_pos two_pos,mul_left_comm,hw]
  rw [← mul_div_assoc,mul_add,mul_add r,mul_left_comm r s,mul_left_comm r l,mul_left_comm r (m/2)]
  simp_rw [mul_sum,hw,hp,hd]
  simp only [← mul_sum]
  ring

end Dispersion

end
end PolarHeat.ClassicalType
