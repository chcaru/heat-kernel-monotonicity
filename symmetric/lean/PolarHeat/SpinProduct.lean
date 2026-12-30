/-
Product expansions for the full and alternating sums over spin frequencies.
-/
import PolarHeat.SpinPhase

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

variable {p q : Finset (Fin (n+1))}

open Complex (I)

lemma spin_total (x : V) :
    ∑ p, exponential (signedSpin r f p) x = (2:ℂ)^(n+1)*↑(spinCos r f x) := by
  let a := spinAngle r f x
  have he : ∏ i, (phase (-a i)+phase (a i)) = (2:ℂ)^(n+1)*↑(spinCos r f x) := by
    simp_rw [add_comm (phase (-a _)),phase_add,prod_mul_distrib]
    simp [spinCos,a]
  rw [← he,prod_add,powerset_univ]
  apply sum_congr rfl
  intro p _
  rw [spin_factor,mul_comm]

lemma spin_alternating (x : V) :
    ∑ p, (-1:ℂ)^#p * exponential (signedSpin r f p) x =
      (2*I)^(n+1)*↑(spinSin r f x) := by
  let a := spinAngle r f x
  have he : ∏ i, (phase (a i)-phase (-a i)) = (2*I)^(n+1)*↑(spinSin r f x) := by
    simp_rw [phase_sub,prod_mul_distrib]
    simp [spinSin,a,mul_pow]
  rw [← he,prod_sub,powerset_univ]
  apply sum_congr rfl
  intro p _
  rw [spin_factor,mul_assoc]

lemma spin_cosine (x : V) :
    ∑ p, Harmonic.wave (signedSpin r f p) x = (2:ℝ)^(n+1)*spinCos r f x := by
  have he := congrArg Complex.re (spin_total (r := r) (f := f) x)
  rw [Complex.re_sum,← Complex.ofReal_ofNat,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] at he
  simpa only [wave_real] using he

end
end PolarHeat.ClassicalType
