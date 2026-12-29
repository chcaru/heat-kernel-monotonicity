/-
Convert a complete eigenspace to a packet. Every active frequency lies in the dual lattice.
-/
import PolarHeat.CollectFrequencies
import PolarHeat.FirstVariation
import PolarHeat.SpectralRays
import PolarHeat.RootLattices

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


variable {τ : Type} {D : Spectrum V τ}

theorem of_spectrum (h : D.Positive) (r : ℝ) :
    ∃ A : Packet V, A.poly = D.layer r := by
  obtain ⟨P,hp⟩ := cosines (D.indices r) (fun i => (D.coeff i).re)
    (fun i => (2 * π)⁻¹ • D.freq i) (fun _ _ => h.nonneg _)
  refine ⟨P,?_⟩
  ext x
  rw [hp,Spectrum.layer]
  apply sum_congr rfl
  intro i _
  rw [h.mode,wave,real_inner_smul_left,mul_inv_cancel_left₀ (by positivity)]

lemma at_zero : A.poly 0 = ∑ v ∈ A.S, A.c v := by simp [poly,weight,wave]

lemma equality (x : V) (h : A.poly x = A.poly 0) (hv : v ∈ A.S) : wave v x = 1 := by
  have e : (∑ w ∈ A.S, A.c w * (1-wave w x)) = 0 := by
    simp only [mul_sub,mul_one,sum_sub_distrib]
    rw [← A.at_zero]
    exact sub_eq_zero.mpr h.symm
  have he := (sum_eq_zero_iff_of_nonneg (fun a ha =>
    mul_nonneg (A.nonneg a) (sub_nonneg.mpr (cos_le_one _)))).mp e v hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (A.pos _ hv).ne')).symm

lemma integrality (h : Periodic L A.poly) (hv : v ∈ A.S) : integerOn L v := by
  intro z hz
  have e : A.poly z = A.poly 0 := by simpa using (h z z hz).symm
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (A.equality z e hv)
  exact ⟨k,mul_left_cancel₀ (show 2*π ≠ 0 by positivity) (by rw [← hk, mul_comm])⟩

end Packet
end
end PolarHeat.Harmonic
