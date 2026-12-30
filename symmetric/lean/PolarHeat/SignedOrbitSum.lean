/-
Single and doubled signed orbits, with the self-conjugate case counted once.
-/
import PolarHeat.PacketOrbitSum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (A : Packet V) {T : Finset V} {f : V → ℝ}
namespace Packet

theorem signed_sum (ha : ∃ v ∈ A.S, v ≠ 0) (hs : ∀ v ∈ A.S, v ≠ 0 → v ∈ T ∨ -v ∈ T)
    (ht : 0 ∉ T) (he : ∀ u ∈ T, ∀ v ∈ T, A.c u = A.c v)
    (hn : (∀ v ∈ T, -v ∈ T) ∨ (∀ v ∈ T, -v ∉ T)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * ∑ v ∈ T, wave v x := by
  classical
  rcases hn with h|h
  · apply A.orbit_sum ha _ ht he
    intro v hv hz
    rcases hs v hv hz with hi|hi
    · exact hi
    simpa using h _ hi
  let U := T.image Neg.neg
  have hb (v) : v ∈ U ↔ -v ∈ T := by simp [U,neg_eq_iff_eq_neg]
  have hh (v) (hv : v ∈ T ∪ U) : ∃ u ∈ T, A.c v = A.c u := by
    rcases mem_union.mp hv with hi|hi
    · exact ⟨v,hi,rfl⟩
    exact ⟨-v,(hb v).mp hi,(A.even v).symm⟩
  obtain ⟨a,hp,hf⟩ := A.orbit_sum ha (T := T ∪ U)
    (fun v hv hz => by rw [mem_union,hb];exact hs _ hv hz)
    (by simp [hb,ht]) (fun u hu v hv => by
      obtain ⟨i,hi,hi'⟩ := hh u hu
      obtain ⟨j,hj,hj'⟩ := hh v hv
      rw [hi',hj',he _ hi _ hj])
  have hd : Disjoint T U := disjoint_left.mpr fun v hv hy => h v hv ((hb _).mp hy)
  have ht' (x : V) : ∑ v ∈ U, wave v x = ∑ v ∈ T, wave v x := by
    rw [show U = T.image Neg.neg from rfl,sum_image (neg_injective.injOn)]
    simp [wave]
  refine ⟨2*a,by positivity,fun x => ?_⟩
  rw [hf,sum_union hd,ht']
  ring

end Packet
end
end PolarHeat.Harmonic
