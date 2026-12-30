/-
A heat packet at the energy of any integral weight contains a top frequency. No minimality assumption is needed.
-/
import PolarHeat.ActiveLevels
import PolarHeat.PacketMaximum

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    {τ : Type} {D : Spectrum V τ} {A : Packet V}

theorem Law.has_frequency (d : Law L R D) (hx : integerOn L x) (he : energy R x = e)
    (ha : Packet.Eigen L R e A) (hp : A.poly = D.layer (rate e)) :
    ∃ v ∈ A.S, energy R v = e := by
  apply ha.maximum d.form d.weyl
  haveI := group.finite d.form
  obtain ⟨q,hq⟩ := (Dynkin.arrangement d.form d.weyl).orient
  obtain ⟨v,hv,hd⟩ := dominant_rep hq x
  have hu : D.layer (rate e) ≠ 0 := by
    apply (d.active hq _).mpr
    exact ⟨v,⟨orbit_integral d.form hx hv,hd⟩,by rw [orbit_energy d.weyl hv,he]⟩
  by_contra hn
  apply hu
  rw [← hp]
  ext1 z
  simp [Packet.poly,Packet.weight,not_nonempty_iff_eq_empty.mp hn]
end
end PolarHeat.Harmonic
