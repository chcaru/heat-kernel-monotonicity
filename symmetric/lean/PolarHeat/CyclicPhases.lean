/-
Phase periodicity and the n−1 coincident phases on the common edge.
-/
import PolarHeat.CyclicTrack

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

def cis (u : ℝ) := Complex.exp ((2*π*u:ℝ)*Complex.I)

lemma cis_add (u v : ℝ) : cis (u+v) = cis u * cis v := by
  simp only [cis,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma cis_unit (u : ℝ) : cis (u + 1) = cis u := by
  rw [cis_add]
  simp [cis,Complex.exp_two_pi_mul_I]

lemma cis_real (u : ℝ) : (cis u).re = cos (2*π*u) := Complex.exp_ofReal_mul_I_re _

lemma cis_sq (u : ℝ) : Complex.normSq (cis u) = 1 := by
  rw [Complex.normSq_eq_norm_sq,cis,Complex.norm_exp]
  simp

lemma cis_sub (u v : ℝ) : cis u * star (cis v) = cis (u-v) := by
  change _ * starRingEnd ℂ _ = _
  rw [cis,cis,cis,← Complex.exp_conj,← Complex.exp_add]
  rw [mul_sub,Complex.ofReal_sub,map_mul,Complex.conj_ofReal,
    Complex.conj_I,sub_mul,mul_neg,sub_eq_add_neg]

lemma Frame.phase_track (h : Frame r e) (i j k : Fin n) (u : ℝ) :
    phase r e (track e i j u) k = if k=j then cis ((1-n:ℝ)*u) else cis u := by
  change cis (atIndex r e _ k) = _
  rw [h.entry_track]
  have ht : u-(n*u-1) = (1-n:ℝ)*u+1 := by ring
  have hs (z : ℝ) : cis (z-1) = cis z := by simpa using (cis_unit (z-1)).symm
  rw [sub_right_comm]
  split_ifs <;> simp only [sub_zero,hs,ht,cis_unit]

end
end PolarHeat.TypeA
