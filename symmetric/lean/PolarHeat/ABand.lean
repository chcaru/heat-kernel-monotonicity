/-
A fixed strict rise for the coroot form of type A from the first heat level.
-/
import PolarHeat.WaveTerm
import PolarHeat.AMinimum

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

open Harmonic Spacing


lemma Frame.slope (h : Frame r e) (hij : i ≠ j) (k) :
    waveSlope (point e i j) (direction e j) (rescale r (e k)) =
      if k = j then 0 else -(2*π) * sin (2*π/((n:ℝ)-1)) := by
  have ht (u) : ⟪rescale r (e k),e u⟫ = (if k = u then 1 else 0) - 1/(n:ℝ) := h.gram k u
  rw [waveSlope,point,direction,real_inner_smul_right,inner_sub_right,inner_neg_right,
    real_inner_smul_right,ht,ht]
  have ha := h.size.ne'
  have hb : (n:ℝ)-1 ≠ 0 := by linarith [h.rank_real]
  by_cases hk : k = j
  · subst k
    rw [if_pos rfl,if_neg hij.symm,show 2*π*(-((0:ℝ)-1/n)-1/((n:ℝ)-1)*(1-1/n)) = 0 by
      field_simp;ring,sin_zero,mul_zero,if_pos rfl]
  rw [if_neg hk, show -(n:ℝ)*(0-1/n) = 1 by field_simp;ring]
  split_ifs
  · rw [show 2*π*(-(1-1/(n:ℝ))-1/((n:ℝ)-1)*(0-1/n)) = 2*π/((n:ℝ)-1)-2*π by
      field_simp;ring,sin_sub_two_pi,mul_one]
  rw [show 2*π*(-(0-1/(n:ℝ))-1/((n:ℝ)-1)*(0-1/n)) = 2*π/((n:ℝ)-1) by
    field_simp;ring,mul_one]

lemma Frame.slope_neg (h : Frame r e) :
    -(2*π) * sin (2*π/((n:ℝ)-1)) < 0 := by
  have hp : 0 < (n:ℝ) - 1 := by linarith [h.rank_real]
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
  exact sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hp).mpr (by
    nlinarith [h.rank_real,pi_pos]))


theorem Weights.rise [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology (coroots e)] [IsZLattice ℝ (coroots e)]
    (h : Weights r m e R) (d : Law (coroots e) R D) : NormalRise (coroots e) D.profile := by
  obtain ⟨A,hA,he,⟨w,hw,hn⟩,hm⟩ := d.first_packet h.attained
  have hz (v) (hv : v ∈ A.S) (hn : v ≠ 0) :=
    (h.bound (A.integrality hA.periodic hv) hn).2 (hm v hv hn)
  obtain ⟨i,hi⟩ := hz w hw hn
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by have := h.rank; omega)
  obtain ⟨j,hj⟩ := exists_ne i
  apply d.first_rise h.attained.lower (h.foot hj.symm)
  rw [← he]
  apply ne_of_lt
  apply A.strict
  · intro v hv hn
    obtain ⟨k,hk⟩ := hz v hv hn
    rcases hk with ha|ha <;> rw [ha] <;>
      simp only [waveSlope_neg,h.slope hj.symm] <;>
      exact ite_nonpos le_rfl h.slope_neg.le
  refine ⟨w,hw,?_⟩
  rcases hi with ha|ha <;> rw [ha] <;>
    simp only [waveSlope_neg,h.slope hj.symm,if_neg hj.symm] <;> exact h.slope_neg
end
end PolarHeat.TypeA
