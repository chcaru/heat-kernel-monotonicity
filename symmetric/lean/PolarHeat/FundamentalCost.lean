/-
Normalized energy of each fundamental orbit from the two dispersion sums.
-/
import PolarHeat.CyclicSelection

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

def single (n : ℕ) (r m : ℝ) (j : ℕ) := (j:ℝ)*(n-j)*(1/n+m/2)/r

def highest (n : ℕ) (r m : ℝ) := (2 + (n-1:ℝ)*m)/r

lemma marker_cost (s : Finset (Fin n)) : linear (marker s) = 2*s.card*(n-s.card:ℝ) := by
  have ht (i j) : |marker s i-marker s j| = (marker s i-marker s j)^2 := by
    unfold marker;split_ifs <;> norm_num
  rw [← binary]
  unfold quadratic linear
  simp_rw [ht]

namespace Weights
variable (h : Weights r m e R)
include h

lemma cost (s : Finset (Fin n)) : energy R (omega r e s) = single n r m s.card := by
  have he (i j) : projection e (omega r e s) i - projection e (omega r e s) j =
      marker s i - marker s j := by rw [h.omega_coord,h.omega_coord,sub_sub_sub_cancel_right];rfl
  apply mul_left_cancel₀ h.pos.ne'
  rw [h.formula]
  simp only [quadratic,linear,he]
  change quadratic (marker s)/(2*n) + m/4 * linear (marker s) = _
  rw [marker_cost,binary,single,mul_div_cancel₀ _ h.pos.ne']
  ring

end Weights
end
end PolarHeat.TypeA
