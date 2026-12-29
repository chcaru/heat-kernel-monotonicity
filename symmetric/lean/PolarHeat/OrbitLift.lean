/-
Lift the certified exceptional list to the tied spectral packet.
-/
import PolarHeat.PairMultiplicity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic


def band (T : Table n) (r : ℝ) (a : Fin n → V) := T.waves.map (frequency r a T.δ)

namespace Setup
variable (h : Setup T r m a R)
include h

lemma nodup : (band T r a).Nodup := by
  apply h.table.orbits.first.once.map
  intro l l' he
  have ht : 0 < (T.δ:ℝ) := by exact_mod_cast h.table.checked.δpos
  exact h.base.injective (smul_right_injective _ (inv_ne_zero ht.ne') he)

lemma invariant : Symmetric a (paired (band T r a)) := by
  have hd (v) (hv : v ∈ band T r a) (i) :
      Harmonic.reflect (a i) v ∈ band T r a := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨_,h.table.orbits.first.stable l hl i,(push_frequency h.diag ..).symm⟩
  have he (v i) : presence (band T r a) (Harmonic.reflect (a i) v) =
      presence (band T r a) v := by
    have hh : Harmonic.reflect (a i) v ∈ band T r a ↔ v ∈ band T r a :=
      ⟨fun h₀ => by simpa only [Harmonic.reflect,Mirror.invol] using hd _ h₀ i,
        fun hv => hd _ hv _⟩
    unfold presence;split_ifs <;> grind
  exact fun v i => by rw [paired,paired,he,← map_neg,he]

lemma entire {F : V → ℝ} (hf : Symmetric a F) :
    ∀ v ∈ band T r a, F v = F (fundamental T r a T.first) := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact propagate (P := fun z => F z = F (fundamental T r a T.first)) h.diag
    h.table.orbits rfl (fun _ h₁ i => (hf _ i).trans h₁) hl

variable [FiniteDimensional ℝ V] [DiscreteTopology (lattice a)] [IsZLattice ℝ (lattice a)]

theorem moment {A : Packet V} (b : Motion a R) (hA : Packet.Eigen (lattice a) R (least T r a R) A)
    (hc : Symmetric a A.c) (hn : ∃ v ∈ A.S, v ≠ 0)
    (hm : ∀ v ∈ A.S,v ≠ 0 → energy R v = least T r a R) :
    fderiv ℝ A.poly (T.e.point (weights T a)) (T.e.direction (weights T a)) ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := hn
  have hr : 0 < A.c (fundamental T r a T.first) :=
    (A.pos v hv).trans_eq (h.minimum_value b hc A.even
      (A.integrality hA.periodic hv) hn (hm _ hv hn).le)
  rw [A.derivative]
  refine nonzero_weight (waveSlope_neg _ _) (waveSlope_zero _ _) h.nodup (h.entire hc) hr
    (m := paired (band T r a) (fundamental T r a T.first)) ?_ ?_
  · exact fun w hw hn => h.minimum_value b h.invariant (paired_even _)
      (A.integrality hA.periodic hw) hn (hm _ hw hn).le
  change ((band T r a).map (waveSlope (T.e.point (weights T a))
    (T.e.direction (weights T a)))).sum ≠ 0
  rw [slope_moment]
  exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (h.table.moment_ne h.diag)

end Setup
end
end PolarHeat.Exceptional
