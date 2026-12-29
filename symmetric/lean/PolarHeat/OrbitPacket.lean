/-
Construct invariant finite packets from invariant sets at one rate.
-/
import PolarHeat.DualBound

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


omit [InnerProductSpace ℝ V] in
lemma uniform {s : Set V} (hf : s.Finite) (hn : ∀ v ∈ s, -v ∈ s) :
    ∃ P : Packet V, (∀ v, v ∈ P.S ↔ v ∈ s) ∧ ∀ v ∈ P.S, P.c v = 1 := by
  classical
  let P : Packet V := {
    S := hf.toFinset
    c := fun v => if v ∈ s then 1 else 0
    even := fun v => by
      have e : -v ∈ s ↔ v ∈ s := ⟨fun h => by simpa using hn _ h,hn v⟩
      simp [e]
    pos := fun v hv => by simp [hf.mem_toFinset.mp hv]
    outside := fun v hv => by simp [mt hf.mem_toFinset.mpr hv] }
  exact ⟨P,fun _ => hf.mem_toFinset,fun v hv => if_pos (hf.mem_toFinset.mp hv)⟩

lemma symmetric_of_pairing (u : V) (h : ∀ v, A.c (Harmonic.reflect u v) = A.c v) :
    A.Symmetry (Harmonic.reflect u) := by
  let T := Harmonic.reflect u
  have he (v) : T (T v) = v := Mirror.invol ..
  have hm (v) (hv : v ∈ A.S) : T v ∈ A.S := by
    rw [mem]; exact (h v).symm ▸ A.mem.mp hv
  intro x
  symm
  refine sum_bij' (fun v _ => T v) (fun v _ => T v) hm hm (fun v _ => he _) (fun v _ => he _)
    (fun v _ => ?_)
  change A.c v * wave v x = A.c (T v) * wave (T v) (T x)
  rw [wave,wave,T.inner_map_map]
  exact congrArg (· * _) (h v).symm

lemma periodic_of_integral (h : ∀ v ∈ A.S, integerOn L v) : Periodic L A.poly :=
  fun x z hz => A.weight_congr fun v hv => wave_periods (h v hv) x z hz

end Packet
end
end PolarHeat.Harmonic
