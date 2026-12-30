/-
Every parity-compatible multidegree is realized by an integral weight.
-/
import PolarHeat.SphereParity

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

def frequency (r : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ) :=
  ∑ i, ((J i:ℝ)/2) • rescale r (f i)

theorem coordinates (h : Chart r f) (J : Fin (n+1) → ℕ) (i) :
    ⟪frequency r f J,f i⟫ = (J i:ℝ)/2 := by
  simp [frequency,sum_inner,real_inner_smul_left,h.dual]

theorem Aligned.integral (ha : Aligned J) (h : Chart r f) :
    integerOn (even f) (frequency r f J) := by
  intro z hz
  refine TypeA.integral_span ?_ hz
  rintro _ ⟨a,b,rfl⟩
  obtain ⟨d,hd⟩ := aligned_iff.mp ha a b
  have he : (J a:ℝ)+J b = d + (d:ℝ) := by exact_mod_cast hd
  exact ⟨d,by rw [inner_add_right,coordinates h,coordinates h,Int.cast_natCast];linarith⟩

theorem integral_iff (h : Chart r f) :
    integerOn (even f) (frequency r f J) ↔ Aligned J := by
  refine ⟨fun hx => ?_,fun ha => ha.integral h⟩
  obtain ⟨K,hK,he⟩ := degrees hx
  have hJK : K = J := by
    ext i
    have h' := he i
    rw [magnitude,coordinates h,abs_of_nonneg (by positivity)] at h'
    exact_mod_cast (show (K i:ℝ) = J i by linarith)
  rwa [← hJK]

end Spheres
end
end PolarHeat.ClassicalType
