/-
All the signed late-time tests, using exact rank-three coefficients and the second layer in C4.
-/
import PolarHeat.RankThreeSpin
import PolarHeat.RankFourRise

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

theorem Family.even_all [DiscreteTopology (even f)] [IsZLattice ℝ (even f)]
    (h : Family r s 0 m f R) (law : Law (even f) R D) (h₀ : ∀ x, D.layer 0 x = 1)
    (hn : 2 ≤ n) (hd : n = 3 → 0 < s)
    (ht : n = 2 → vectorPrice n m s = halfPrice n m s → m = 1 ∧ s = 3) :
    NormalRise (even f) D.profile := by
  rcases lt_trichotomy (vectorPrice n m s) (halfPrice n m s) with hv|hv|hv
  · exact h.even_vector hn law hv
  · obtain ⟨rfl,rfl⟩ := ht (fewer h.middle.le h.short hn hd hv.ge) hv
    have hn := fewer h.middle.le h.short hn hd hv.ge
    subst n
    exact Band.tie_rise h law h₀
  have hr := fewer h.middle.le h.short hn hd hv.le
  subst n
  obtain ⟨hj,hk,he⟩ := two hn
  apply track_rise law (Band.spin_term h law hv) (h.foot hj hk he) (c := 3*π*√3/8) (by positivity)
  simp_rw [h.spin_track hj hk he]
  exact third_cube

theorem Family.test_all [DiscreteTopology L] [IsZLattice ℝ L]
    (h : Family r s l m f R) (law : Law L R D) (h₀ : ∀ x, D.layer 0 x = 1)
    (ht : n = 2 → l = 0 → vectorPrice n m s = halfPrice n m s → m = 1 ∧ s = 3)
    (hu : ¬Listed f s l L) : NormalRise L D.profile := by
  unfold Listed at hu
  push Not at hu
  have hn : 2 ≤ n := by have := h.rank;omega
  rcases h.forms law.form with hc|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,he,_,b,hb,rfl⟩
  · exact (hu.2.2 hc).elim
  · exact h.even_all law h₀ hn (fun e => lt_of_le_of_ne h.short fun he =>
      hu.2.1 e he.symm rfl) (fun e => ht e rfl)
  · exact h.full_rise hn (fun e => lt_of_le_of_ne h.long fun he => hu.2.1 e rfl he.symm) law
  have h₃ : n ≠ 3 := fun e => hu.2.1 e rfl rfl
  exact hb.extension_rise (by have := Nat.even_iff.mp he;omega) he law

end
end PolarHeat.ClassicalType
