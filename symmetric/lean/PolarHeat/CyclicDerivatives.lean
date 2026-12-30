/-
Exact derivatives of the two elementary and one squared-modulus tests at the perpendicular point.
-/
import PolarHeat.ElementaryTrack
import PolarHeat.EdgeAngles

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}
open Harmonic Spacing
namespace Frame
variable (h : Frame r e)
include h

theorem derivative_one (i j) :
    HasDerivAt (fun u => (elementary r e 1 (track e i j u)).re)
      (-2*π*(n-1:ℝ)*sin (2*π*middlePoint n)) (middlePoint n) := by
  simp only [h.one_real]
  have ht := hasDerivAt_id' (middlePoint n)
  have hd := (((ht.const_mul (2*π)).cos).const_mul (n-1:ℝ)).add
    (((ht.const_mul (1-n:ℝ)).const_mul (2*π)).cos)
  rw [(turns h.rank).1,mul_neg_one,sin_neg,sin_two_pi] at hd
  convert! hd using 1
  ring

theorem derivative_two (i j) :
    HasDerivAt (fun u => (elementary r e 2 (track e i j u)).re)
      (-2*π*(n-1:ℝ)*(n-2:ℝ)*(sin (4*π*middlePoint n)-sin (2*π*middlePoint n)))
      (middlePoint n) := by
  simp only [h.two_real]
  have ht := hasDerivAt_id' (middlePoint n)
  have hd := (((ht.const_mul (4*π)).cos).const_mul (((n:ℝ)-1)*(n-2)/2)).add
    ((((ht.const_mul (2-n:ℝ)).const_mul (2*π)).cos).const_mul (n-1:ℝ))
  rw [(turns h.rank).2.1,mul_sub (2*π) (middlePoint n) 1,mul_one (2*π),sin_sub_two_pi] at hd
  convert! hd using 1
  ring

theorem derivative_pair (i j) :
    HasDerivAt (fun u => ‖elementary r e 1 (track e i j u)‖^2)
      (-4*π*n*(n-1:ℝ)*sin (2*π*middlePoint n)) (middlePoint n) := by
  simp only [h.norm_track]
  have ht := hasDerivAt_id' (middlePoint n)
  have hd := (((ht.const_mul (2*π*n)).cos).const_mul (2*(n-1:ℝ))).const_add (((n:ℝ)-1)^2+1)
  rw [mul_assoc (2*π) (n:ℝ) (middlePoint n),(turns h.rank).2.2,mul_add,mul_one,
    sin_add_two_pi] at hd
  convert! hd using 1
  ring

end Frame
end
end PolarHeat.TypeA
