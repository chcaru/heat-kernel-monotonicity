/-
The signed derivative of the full first layer, including the two-sphere-dimension resonance.
-/
import PolarHeat.SphereFirstProjection
import PolarHeat.SphereEdgeSlopes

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

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
include h hj hk he

variable {τ : Type} {D : Spectrum V τ}

omit h hj hk he in
def edgeSlope (n : ℕ) (s : ℝ) :=
  if n = 2 ∧ s = 1 then (-90+81)*π*√3/8 else -3*(s+4)*(s+2)*π*√3/4

omit h hj hk he in
theorem edgeSlope_neg (hs : 0 < s) : edgeSlope n s < 0 := by
  unfold edgeSlope
  split
  · rw [show (-90:ℝ)+81 = -9 by norm_num,neg_mul,neg_mul,neg_div,neg_lt_zero]
    positivity
  rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_div,neg_lt_zero]
  positivity

theorem edge_derivative (p : Formula r s f D) (hs : 1 ≤ s) (hn : 2 ≤ n) :
    HasDerivAt (fun u : ℝ => D.layer (rate (minimum n r 0 s)) (f 0 + u • direction f j k))
      (edgeSlope n s) (1/3:ℝ) := by
  have ha := quadratic_slope h hj hk he (s := s) (by linarith)
  rw [p.first_layer h.positive hs hn,edgeSlope]
  split
  · rename_i ht
    have hb := ha.add (linear_slope h hj hk he s)
    convert hb using 1 <;> try rfl
    rw [ht.1,ht.2]
    ring
  rw [add_zero];exact ha

end Spheres
end
end PolarHeat.ClassicalType
