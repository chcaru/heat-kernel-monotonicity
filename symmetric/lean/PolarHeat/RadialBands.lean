/-
Frequency exclusion for every radial heat law, with all positive-time and spatial quantifiers explicit.
-/
import PolarHeat.BandBound

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def Floor (L : Submodule ℤ V) (R : ι → Factor V) (e : ℝ) :=
  ∀ v, integerOn L v → v ≠ 0 → e ≤ energy R v

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ} {e : ℝ}

structure RadialLaw (L : Submodule ℤ V) (R : ι → Factor V) (D : Spectrum V τ) : Prop where
  form : CentralForm R L
  positive : D.Positive
  periodic : ∀ t, 0 < t → Periodic L (D.profile t)
  invariant : ∀ i t, 0 < t → ∀ x, D.profile t (reflect (R i).a x) = D.profile t x
  equation : ∀ t, 0 < t → ∀ x, Free R x → HasDerivAt (fun s => D.profile s x)
    (radialOp R (D.profile t) x) t

namespace RadialLaw

variable (p : RadialLaw L R D)
include p

theorem packet (e : ℝ) : ∃ A : Packet V, Packet.Eigen L R e A ∧ A.poly = D.layer (rate e) := by
  obtain ⟨A,h⟩ := Packet.of_spectrum p.positive (rate e)
  refine ⟨A,⟨h ▸ D.layer_periodic p.periodic _,?_,?_⟩,h⟩
  · intro i x
    rw [h]
    exact D.layer_symmetry (p.invariant i) _ _
  intro x hx
  rw [h]
  exact D.layer_equation R x (fun t ht => p.equation t ht x hx) (rate e)

lemma first (f : Floor L R e) : D.First (rate e) := by
  intro b hb x
  let d := b/(2*π)^2
  have hd : rate d = b := mul_div_cancel₀ _ (by positivity)
  have hl : d < e := by
    rw [← hd] at hb
    exact lt_of_mul_lt_mul_left hb (sq_nonneg _)
  obtain ⟨A,ha,he⟩ := p.packet d
  rw [hd] at he
  rw [← he]
  exact ha.constant p.form (fun v hv hn => hl.trans_le (f v hv hn)) x

lemma first_rise [DiscreteTopology L] (f : Floor L R e) (h : Foot L x v)
    (hn : fderiv ℝ (D.layer (rate e)) x v ≠ 0) : NormalRise L D.profile :=
  h.rise (D.regular p.periodic) (D.leading (p.first f) hn)

end RadialLaw
end
end PolarHeat.Harmonic
