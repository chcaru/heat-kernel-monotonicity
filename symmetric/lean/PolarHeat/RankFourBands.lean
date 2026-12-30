/-
Every lower heat band in C4 is constant or the first mixed band. Hence every earlier gradient vanishes.
-/
import PolarHeat.RankFourGap
import PolarHeat.FullMixedRise
import PolarHeat.EnergyParts

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {f : Fin (3+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (3+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

namespace Full

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
variable [DiscreteTopology (half f)] [IsZLattice ℝ (half f)]
variable (h : Family r 0 l m f R) (hl : 0 < l) (law : Law (half f) R D)
include h hl law

omit [DiscreteTopology (half f)] [IsZLattice ℝ (half f)] in
theorem only_mixed (a : ℝ) (ha : a < rate (doubled 3 r 0 l m)) :
    (∀ x, D.layer a x = D.layer a 0) ∨ a = rate (mixedCost 3 r 0 l m) := by
  let e := a / (2*π)^2
  have hr : rate e = a := mul_div_cancel₀ _ (by positivity)
  have he : e < doubled 3 r 0 l m := by
    rw [← hr] at ha
    exact lt_of_mul_lt_mul_left ha (sq_nonneg _)
  by_cases hb : a < rate (mixedCost 3 r 0 l m)
  · exact .inl (law.first (h.dispersion.mid_attained h.rank).lower _ hb)
  have ht := le_of_not_gt hb
  have hz : 0 < e := by
    have hu := (h.dispersion.mid_attained h.rank).positive
    have hp : 0 < a := lt_of_lt_of_le (show 0 < rate _ from mul_pos (by positivity) hu) ht
    unfold e;positivity
  obtain ⟨A,hA,hp⟩ := law.packet e
  rw [hr] at hp
  by_cases hw : A.S.Nonempty
  · obtain ⟨v,hv,hc⟩ := hA.maximum law.form law.weyl hw
    have hn : v ≠ 0 := by intro h₀;rw [h₀] at hc;simp [energy] at hc;linarith
    have hd := (second_candidates h.dispersion hl (A.integrality hA.periodic hv) hn
      (hc.trans_le he.le)).resolve_right fun g => he.ne (hc.symm.trans g.1)
    exact .inr (hr.symm.trans (congrArg rate (hc.symm.trans hd.1)))
  exact .inl fun x => by simp [← hp,Packet.poly,Packet.weight,not_nonempty_iff_eq_empty.mp hw]

lemma lower_gradients : VanishBefore D (center f) (rate (doubled 3 r 0 l m)) := by
  intro a ha
  rcases only_mixed h hl law a ha with hc|rfl
  · rw [funext hc,fderiv_const_apply]
  exact full_four h law

end Full

end
end PolarHeat.ClassicalType
