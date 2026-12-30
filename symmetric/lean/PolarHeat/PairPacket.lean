/-
The ordered-pair packet gives the squared first elementary norm up to a constant.
-/
import PolarHeat.HighestWaves
import PolarHeat.PacketOrbitSum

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

variable {A : Packet V} (h : Frame r e)
    (p : ∀ i j, A.Symmetry (Harmonic.reflect (root r e i j)))
include h p

lemma Frame.pair_packet
    (ha : ∃ v ∈ A.S, v ≠ 0) (hs : ∀ v ∈ A.S, v ≠ 0 → Pair r e v) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * (‖elementary r e 1 x‖^2 - n) := by
  classical
  let f := fun z : Fin n × Fin n => root r e z.1 z.2
  let T := (ordered n).image f
  have hh (v) (hv : v ∈ A.S) (hn : v ≠ 0) : v ∈ T := by
    obtain ⟨i,j,he,rfl⟩ := hs _ hv hn
    exact mem_image.mpr ⟨(i,j),in_ordered.mpr he,rfl⟩
  have ht : 0 ∉ T := by
    intro he
    obtain ⟨⟨i,j⟩,hc,hz⟩ := mem_image.mp he
    have hn : i ≠ j := in_ordered.mp hc
    have hb := h.root_value i j i
    change root r e i j = 0 at hz
    rw [hz,inner_zero_left,if_pos rfl,if_neg hn.symm] at hb
    norm_num at hb
  have he (u) (hu : u ∈ T) (v) (hv : v ∈ T) : A.c u = A.c v := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact h.same_pair p (in_ordered.mp hz) (in_ordered.mp hw)
  have hi : Set.InjOn f (ordered n : Set (Fin n × Fin n)) :=
    fun _ hu _ _ he => Prod.ext (h.pair_injective (in_ordered.mp hu) he).1
      (h.pair_injective (in_ordered.mp hu) he).2
  obtain ⟨a,hp,hf⟩ := A.orbit_sum ha hh ht he
  refine ⟨a,hp,fun x => ?_⟩
  rw [hf,← highest_cos r e x]
  unfold T
  rw [sum_image hi]

end
end PolarHeat.TypeA
