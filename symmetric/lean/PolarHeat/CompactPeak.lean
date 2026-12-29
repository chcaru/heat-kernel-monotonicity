/-
A positive violation would yield a simultaneous maximum in
inverse time, direction and position. Neither a starting bump
nor an exchange of a spatial maximum with a point-source limit
is assumed.
-/
import PolarHeat.InitialBound

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Gaussian
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L : Submodule ℤ V} [DiscreteTopology L] {a b d R : ℝ} {K D : Set V}

lemma joint_continuous (L : Submodule ℤ V) [DiscreteTopology L] (ha : 0 < a)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hD : ∀ v ∈ D, ‖v‖ ≤ 1) :
    ContinuousOn (fun p : ℝ × V × V => tilted L p.1 p.2.1 p.2.2) (Set.Icc a b ×ˢ D ×ˢ K) := by
  refine (continuous_fst.pow _).continuousOn.mul ?_
  refine continuousOn_tsum
    (f := fun z : L => fun p : ℝ × V × V => A p.1 p.2.1 (p.2.2 - (z : V)))
    (fun z => ?_) (major_sum L ha R 1) ?_
  · unfold A bell
    fun_prop
  · exact fun z p hp => boundA ha hp.1.1 (hR _ hp.2.2) (hD _ hp.2.1) (z : V)

lemma attain {K D : Set V} (hd : 0 < d) (hc : IsCompact K) (hc' : IsCompact D)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hD : ∀ v ∈ D, ‖v‖ ≤ 1)
    (h : ∀ x ∈ K, ∀ v ∈ D, 0 ≤ ⟪x,v⟫)
    (hg : ∀ x ∈ K, ∀ z ∈ L, z ≠ 0 → d ≤ ‖x - z‖ ^ 2)
    (ha : 0 < a) {v x : V} (hv : v ∈ D) (hx : x ∈ K) (hp : 0 < tilted L a v x) :
    ∃ s, 0 < s ∧ ∃ p ∈ D, ∃ y ∈ K, 0 < tilted L s p y ∧
      (∀ t, s ≤ t → tilted L t p y ≤ tilted L s p y) ∧
      ∀ w ∈ D, ∀ z ∈ K, tilted L s w z ≤ tilted L s p y := by
  obtain ⟨b', hb'⟩ := eventually_atTop.mp (uniform_decay hd hR hD h hg hp)
  let t := max a b'
  have ht : a ∈ Set.Icc a t := ⟨le_rfl, le_max_left ..⟩
  obtain ⟨⟨s,p,y⟩, hm, hm'⟩ := (isCompact_Icc.prod (hc'.prod hc)).exists_isMaxOn
    ⟨(a,v,x), ht, hv, hx⟩ (joint_continuous L ha hR hD)
  have ha' : tilted L a v x ≤ tilted L s p y := @hm' (a,v,x) ⟨ht,hv,hx⟩
  refine ⟨s, ha.trans_le hm.1.1, p, hm.2.1, y, hm.2.2, hp.trans_le ha', ?_, ?_⟩
  · intro u hu
    rcases le_total t u with ht' | ht'
    · exact (hb' u ((le_max_right ..).trans ht') p hm.2.1 y hm.2.2).le.trans ha'
    · exact @hm' (u,p,y) ⟨⟨hm.1.1.trans hu, ht'⟩, hm.2⟩
  · exact fun w hw z hz => @hm' (s,w,z) ⟨hm.1,hw,hz⟩
end
end PolarHeat.Gaussian
