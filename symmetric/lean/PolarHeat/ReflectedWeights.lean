/-
A symmetry of a finite cosine sum gives a symmetry of the entire weighted set of frequencies.
-/
import PolarHeat.LayerPacket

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


variable {T : V ≃ₗᵢ[ℝ] V}

def Symmetry (A : Packet V) (T : V ≃ₗᵢ[ℝ] V) := ∀ x, A.poly (T x) = A.poly x

lemma reflect (h : A.Symmetry T) (v : V) : A.c (T v) = A.c v := by
  obtain ⟨Φ,hΦ⟩ := probe (pair_even v)
  have hw (u : V) : Φ (fun x => wave u (T x)) = pairAt (T v) u := by
    have he : (fun x => wave u (T x)) = wave (T.symm u) := by
      ext x
      have e := T.inner_map_map (T.symm u) x
      rw [T.apply_symm_apply] at e
      simp only [wave,e]
    have e1 : v = T.symm u ↔ T v = u := by rw [← T.injective.eq_iff,T.apply_symm_apply]
    have e2 : v = -(T.symm u) ↔ T v = -u := by rw [← map_neg,← T.injective.eq_iff,T.apply_symm_apply]
    rw [he,hΦ,pairAt,pairAt,e1,e2]
  have h₁ : Φ (fun x => A.poly (T x)) = A.weight (pairAt (T v)) := by
    unfold poly
    rw [A.interchange]
    exact A.weight_congr fun u _ => hw u
  rw [funext h,A.read hΦ,A.value,A.value] at h₁
  exact (mul_left_cancel₀ two_ne_zero h₁).symm

lemma invariant (h : A.Symmetry T) (g : V → ℝ) :
    A.weight (fun v => g (T v)) = A.weight g := by
  apply sum_bij' (fun v _ => T v) (fun v _ => T.symm v)
  · intro v hv; rw [A.mem,A.reflect h];exact A.mem.mp hv
  · intro v hv
    rw [A.mem,← A.reflect h (T.symm v),T.apply_symm_apply]
    exact A.mem.mp hv
  · exact fun _ _ => T.symm_apply_apply _
  · exact fun _ _ => T.apply_symm_apply _
  exact fun v _ => by rw [A.reflect h]

end Packet
end
end PolarHeat.Harmonic
