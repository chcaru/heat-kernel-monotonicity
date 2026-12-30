/-
Explicit late rises on both half-spin quotients from the computed edge derivatives.
-/
import PolarHeat.SignedEdgeDerivative
import PolarHeat.ExtendedFoot
import PolarHeat.CyclicTransfer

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

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

lemma track_rise [DiscreteTopology L] {ρ c : ℝ} {F : V → ℝ}
    (law : Law L R D) (a : TypeA.Leading D ρ F)
    (hp : Foot L (point f j k) (direction f j k)) (hc : c ≠ 0)
    (hd : HasDerivAt (fun u => F (track f j k u)) c (1/3)) :
    NormalRise L D.profile := by
  have hu := hd.scomp_of_eq (0:ℝ) (show HasDerivAt (fun u : ℝ => 1/3+u) 1 0 by
    exact (hasDerivAt_id' (0:ℝ)).const_add (1/3:ℝ)) (by simp)
  have h₀ : HasDerivAt (fun u : ℝ => F (point f j k + u • direction f j k)) c 0 := by
    simpa only [Function.comp_def,point,track,add_smul,add_assoc,smul_eq_mul,one_mul] using hu
  obtain ⟨b,hb,ht⟩ := a.derivative h₀
  exact hp.rise (D.regular law.periodic) (D.leading a.2.1 (by rw [ht];exact mul_ne_zero hb.ne' hc))

theorem Family.extension_rise [DiscreteTopology (extension f)] [IsZLattice ℝ (extension f)]
    (h : Family r 0 0 m f R) (hn : 5 ≤ n) (hc : Even (n+1)) (law : Law (extension f) R D) :
    NormalRise (extension f) D.profile := by
  obtain ⟨hj,hk,he⟩ := two (n := n) (by omega)
  have hp := h.extended_foot hn hc hj hk he
  rcases eq_or_ne n 5 with rfl|ht
  · exact track_rise law (h.six_term law) hp (by positivity)
      (h.selected_derivative (by decide) hc hj hk he)
  have ha : 7 ≤ n := by have := Nat.even_iff.mp hc;omega
  have hb : 0 < (n:ℝ)-3 := by linarith [show (7:ℝ) ≤ n by exact_mod_cast ha]
  exact track_rise law (h.ext_term ha law) hp (neg_ne_zero.mpr (by positivity))
    (h.mixed_derivative hj hk he)

theorem Family.even_vector [DiscreteTopology (even f)] [IsZLattice ℝ (even f)]
    (h : Family r s 0 m f R) (hn : 2 ≤ n) (law : Law (even f) R D)
    (hp : vectorPrice n m s < halfPrice n m s) : NormalRise (even f) D.profile := by
  obtain ⟨hj,hk,he⟩ := two hn
  exact track_rise law (h.vector_term law hp) (h.foot hj hk he)
    (neg_ne_zero.mpr (by positivity)) (h.vector_derivative hj hk he)

end
end PolarHeat.ClassicalType
