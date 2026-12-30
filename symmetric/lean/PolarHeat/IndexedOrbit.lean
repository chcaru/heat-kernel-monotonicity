/-
Finite parametrizations up to sign of a positive orbit in a spectral packet.
-/
import PolarHeat.PairSymmetries
import PolarHeat.SignedOrbitSum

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

def supportedAway (A : Packet V) (P : V → Prop) := ∀ v ∈ A.S, v ≠ 0 → P v
def activePacket (A : Packet V) := ∃ v ∈ A.S, v ≠ 0

lemma indexed {I : Type} {S : Finset I} {v : I → V}
    (ha : activePacket A)
    (hs : supportedAway A (fun u => ∃ i ∈ S, u = v i ∨ u = -v i))
    (hc : ∀ i ∈ S, ∀ j ∈ S, A.c (v i) = A.c (v j))
    (hi : Set.InjOn v S) (hn : ∀ i ∈ S, ∀ j ∈ S, v i ≠ -v j) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * ∑ i ∈ S, Harmonic.wave (v i) x := by
  classical
  have hz : 0 ∉ S.image v := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact hn i hi i hi (by rw [e,neg_zero])
  have hd : ∀ u ∈ S.image v, -u ∉ S.image v := by
    intro u h h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,e⟩ := mem_image.mp h'
    exact hn j hj i hi e
  have he : ∀ u ∈ S.image v, ∀ w ∈ S.image v, A.c u = A.c w := by
    intro u hu w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact hc _ hi _ hj
  have hh : ∀ u ∈ A.S, u ≠ 0 → u ∈ S.image v ∨ -u ∈ S.image v := by
    intro u hu hn
    obtain ⟨i,hi,h|h⟩ := hs u hu hn
    · exact .inl (mem_image.mpr ⟨i,hi,h.symm⟩)
    exact .inr (mem_image.mpr ⟨i,hi,by rw [h,neg_neg]⟩)
  obtain ⟨a,hp,h⟩ := A.signed_sum ha hh hz he (.inr hd)
  exact ⟨a,hp,fun x => by rw [h,sum_image hi]⟩

lemma Paired.axis_equal (h : Paired f A) (c : ℝ) (i j) :
    A.c (c • f i) = A.c (c • f j) := by
  obtain ⟨T,ht,he⟩ := h.swap i j
  rw [← A.reflect ht (c • f i),map_smul,he,Equiv.swap_apply_left]

end
end PolarHeat.ClassicalType
