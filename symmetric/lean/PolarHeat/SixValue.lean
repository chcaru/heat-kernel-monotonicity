/-
The exact order-three derivative, using only the sine at π/3 and angle identities.
-/
import PolarHeat.SixGrouping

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

namespace Six

def radialSum (a : ℤ) : ℝ := ((a:ℝ)/6)*sin (2*π*(a/6:ℝ))

theorem radial_value : ∑ s ∈ triples, radialSum (total s) = -1 / √3 := by
  have he : Function.Even radialSum := by
    intro a
    rw [radialSum,radialSum,Int.cast_neg,neg_div,mul_neg,sin_neg,neg_mul_neg]
  rw [grouped radialSum he (by simp [radialSum])]
  have hh : 0 < √3 := by positivity
  have hq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [radialSum,Int.cast_ofNat,Int.cast_one]
  rw [show 2*π*(1/6)=π/3 by ring,show 2*π*(2/6)=π-π/3 by ring,
    show 2*π*(3/6)=π by ring,show 2*π*(4/6)=π/3+π by ring,sin_pi_sub,
    sin_add_pi,sin_pi,sin_pi_div_three]
  apply (eq_div_iff hh.ne').mpr
  nlinarith

lemma radial_derivative (a : ℤ) :
    HasDerivAt (fun u : ℝ => cos (2*π*(u*((a:ℝ)/6)))) (-2*π*radialSum a) 1 := by
  have he := (((hasDerivAt_id' (1:ℝ)).mul_const ((a:ℝ)/6)).const_mul (2*π)).cos
  rw [one_mul] at he
  convert! he using 1
  rw [radialSum]
  ring

end Six
end
end PolarHeat.TypeA
