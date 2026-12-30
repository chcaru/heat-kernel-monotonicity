/-
Every signed coordinate involution preserves the full period lattice and gives an extra symmetry.
-/
import PolarHeat.ExtraFromMass
import PolarHeat.SignedReflections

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

lemma signed_half (hp : SignedAxes f T) : ∀ z ∈ half f, T z ∈ half f := by
  obtain ⟨p,hp⟩ := hp
  have ha (z) (hz : z ∈ cube f) : T z ∈ cube f := by
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      rcases hp i with he|he <;> rw [he]
      · exact unit_mem _ _
      exact (cube f).neg_mem (unit_mem _ _)
    | zero => simp
    | add _ _ _ _ hi hj => rw [map_add];exact (cube f).add_mem hi hj
    | smul _ _ _ hi => rw [map_zsmul];exact (cube f).smul_mem _ hi
  have hb : T (halfSum f) - halfSum f ∈ cube f := by
    rw [halfSum,map_smul,map_sum]
    rw [← Equiv.sum_comp p f,← smul_sub,← sum_sub_distrib,smul_sum]
    refine (cube f).sum_mem fun i _ => ?_
    rcases hp i with he|he
    · simp [he]
    rw [he,show (1/2:ℝ) • (-f (p i)-f (p i)) = -f (p i) by module]
    exact (cube f).neg_mem (unit_mem _ _)
  have hv : T (halfSum f) ∈ half f := by
    have hh : halfSum f ∈ half f := Submodule.mem_sup_right (Submodule.subset_span rfl)
    exact ((half f).sub_mem_iff_left hh).mp (cube_le _ hb)
  intro z hz
  obtain ⟨u,hu,v,hv',rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv'
  rw [map_add,map_zsmul]
  exact (half f).add_mem (cube_le _ (ha _ hu)) ((half f).smul_mem _ hv)

lemma Dispersion.extra {d : ι → ℕ} (h : Dispersion r s l m f R)
    (c : Simple R) (hn : Natural R d) (hp : SignedAxes f T) (hi : T*T = 1) :
    Extra R (half f) d T := by
  have ht : CubeList R (rescale r ∘ f) := ⟨s,l,m,h.short,h.long,h.middle,h.rows⟩
  exact mass_extra c hn (ht.invariant (hp.dual r)) hi (signed_half hp)

end
end PolarHeat.ClassicalType
