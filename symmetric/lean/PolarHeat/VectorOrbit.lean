/-
Each vector frequency averages to the same symmetric mode.
-/
import PolarHeat.SpinOrbit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable {a b c x y z : V} {u v w t r m s : ℝ} {A : Packet V}
    {ι : Type} [Fintype ι] {R : ι → Factor V} {f : Fin 3 → V}


lemma signs_single (q : Axes r a b c) (x : V) :
    signs a b c (Harmonic.wave a) x = 4*Z (angle a x) ∧
    signs a b c (Harmonic.wave b) x = 4*Z (angle b x) ∧
    signs a b c (Harmonic.wave c) x = 4*Z (angle c x) := by
  have hba := (real_inner_comm a b).trans q.ab
  have hca := (real_inner_comm a c).trans q.ac
  have hcb := (real_inner_comm b c).trans q.bc
  have he (v x : V) : Harmonic.wave v x = Z (angle v x) := by rw [Harmonic.wave,Z,angle,mul_assoc]
  have hz (t : ℝ) : Z (-t) = Z t := by simp [Z]
  simp only [signs,he,self,fixed x q.ab,fixed x q.bc,fixed x q.ac,
    fixed x hba,fixed x hca,fixed x hcb,hz]
  exact ⟨by ring,by ring,by ring⟩

lemma vector_orbit (q : Axes r a b c) (hz : z = a ∨ z = b ∨ z = c) :
    sumOrbit a b c (Harmonic.wave z) = (4:ℝ) • vector a b c := by
  ext1 x
  rcases hz with rfl | rfl | rfl <;>
    simp only [sum_apply,(signs_single q _).1,(signs_single q _).2.1,
      (signs_single q _).2.2,(q.rotate _).1,(q.rotate _).2.1,(q.rotate _).2.2,vector,sig,
      Pi.smul_apply,smul_eq_mul] <;> ring

lemma normal_orbit (h : Family (n := 2) r s 0 m f R) {i : Fin 3}
    (he : z = rescale r (f i) ∨ z = -rescale r (f i)) :
    sumOrbit (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) (Harmonic.wave z) =
      (4:ℝ) • vector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) := by
  have hz : Harmonic.wave z = Harmonic.wave (rescale r (f i)) := by
    ext1 x
    rcases he with h|h <;> simp [Harmonic.wave,h]
  rw [hz]
  exact vector_orbit (polar h).toAxes (by fin_cases i <;> simp +decide)
end
end PolarHeat.ClassicalType.Band
