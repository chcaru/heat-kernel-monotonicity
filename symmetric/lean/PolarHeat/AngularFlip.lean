/-
Coordinate sign action on individual Fourier phases.
-/
import PolarHeat.ZonalAxes
import PolarHeat.AxisOrbit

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

variable {A : Packet V} {S : Finset (Fin (n+1))}

def phase (r : ℝ) (f : Fin (n+1) → V) (x v : V) (i : Fin (n+1)) :=
  2*π*⟪v,f i⟫ * entry r f x i

theorem phase_flip (h : Chart r f) (x v : V) (i j : Fin (n+1)) :
    phase r f x (Harmonic.reflect (rescale r (f i)) v) j =
      if i = j then -phase r f x v j else phase r f x v j := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    have h' := reflect_pair (rescale r (f i)) v
    conv_lhs at h' => rhs; rw [rescale]
    conv_rhs at h' => arg 1; rhs; rw [rescale]
    rw [real_inner_smul_right,real_inner_smul_right,← mul_neg] at h'
    rw [phase,phase,mul_left_cancel₀ (inv_ne_zero h.positive.ne') h']
    ring
  rw [if_neg e,phase,reflect_eq,inner_sub_left,real_inner_smul_left,h.dual,if_neg e,
    mul_zero,sub_zero]
  rfl

theorem symmetry (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R)
    (ha : A.Symmetric R) (i) : A.Symmetry (Harmonic.reflect (rescale r (f i))) := by
  obtain ⟨j,hj,_⟩ := axis_root h hs p i
  rcases hj with he|he
  · rw [he]; exact ha j
  rw [he,Band.neg_reflect]; exact ha j

end Spheres
end
end PolarHeat.ClassicalType
