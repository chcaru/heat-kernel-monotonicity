/-
Regular points are dense, including when V is zero dimensional.
-/
import PolarHeat.ReflectedPair
import PolarHeat.Transverse
import PolarHeat.RootRestriction

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


omit [Fintype ι] in
lemma close_regular (q : CentralForm R L) (x : V) (s : Finset ι) :
    x ∈ closure {y | ∀ i ∈ s, ¬(R i).Singular y} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    apply closure_minimal _ isClosed_closure ih
    intro y hy
    let a := (1/2:ℝ) • Deck.axis R j
    have ha : ¬(R j).Singular a := by
      simp only [Factor.Singular,Factor.phase,a,real_inner_smul_right,q.periods.eval,mul_one,
        mul_one_div,sin_pi_div_two,one_ne_zero,not_false_eq_true]
    have hd : Tendsto (fun t : ℝ => y+t • a) (𝓝[>] 0) (𝓝 y) := by
      have hc : Continuous (fun t : ℝ => y+t • a) := by fun_prop
      simpa using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
    refine mem_closure_of_tendsto hd ?_
    have ho (i) (hi : i ∈ s) : ∀ᶠ t in 𝓝[>] (0:ℝ), ¬(R i).Singular (y+t • a) := by
      have hc : Continuous (fun z => Real.sin ((R i).phase z)) := by unfold Factor.phase;fun_prop
      exact ((hc.tendsto _).comp hd).eventually_ne (hy i hi)
    filter_upwards [PDE.Factor.move ha y,(eventually_all_finite s.finite_toSet).mpr ho]
      with t ht he
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact ht
    exact he i h

theorem free_dense (q : CentralForm R L) : Dense {x | Free R x} := by
  intro x
  simpa [Free] using close_regular q x univ
end
end PolarHeat.Harmonic
