/-
The least nonzero restricted energy is attained by a nonconstant level of the heat kernel.
-/
import PolarHeat.InitialProjection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    {e : ℝ} {n : ι → ℕ} {A : Packet V}


open MeasureTheory

structure Law (L : Submodule ℤ V) (R : ι → Factor V) (D : Spectrum V τ) : Prop
    extends RadialLaw L R D where
  weyl : Weyl R
  dimensions : ∃ n, Natural R n
  heat : ∀ t, 0 < t → ∀ x, 0 < D.profile t x
  pole : Concentrates L D.profile

structure Attained (L : Submodule ℤ V) (R : ι → Factor V) (e : ℝ) : Prop where
  lower : Floor L R e
  exists_min : ∃ v, integerOn L v ∧ v ≠ 0 ∧ energy R v = e

omit [FiniteDimensional ℝ V] in
lemma Attained.positive (h : Attained L R e) : 0 < e := by
  obtain ⟨v,-,hn,he⟩ := h.exists_min
  exact (pow_pos (norm_pos_iff.mpr hn) 2).trans_le ((energy_le R v).trans_eq he)

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem Law.nonconstant (d : Law L R D) (a : Attained L R e) :
    ¬∀ x, D.layer (rate e) x = D.layer (rate e) 0 := by
  intro he
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨v,hv,hn,h₁⟩ := a.exists_min
  obtain ⟨f,hf,hp⟩ := a.lower.witness d.form d.weyl hv hn h₁
  obtain ⟨n,hn⟩ := d.dimensions
  obtain ⟨μ,pr,K,b⟩ := exists_average L
  have h := b.coefficient d.toRadialLaw hn hf d.heat d.pole
  have h₀ := b.mean_zero d.form hn hf a.positive.ne'
  have hm := b.mass_pos d.toRadialLaw hn (d.heat 1 one_pos)
  rw [funext he,integral_mul_const,h₀,zero_mul] at h
  exact (mul_pos hp hm).ne h

theorem Law.first_packet (d : Law L R D) (a : Attained L R e) :
    ∃ A : Packet V, Packet.Eigen L R e A ∧ A.poly = D.layer (rate e) ∧
      (∃ v ∈ A.S, v ≠ 0) ∧ ∀ v ∈ A.S, v ≠ 0 → energy R v = e := by
  obtain ⟨B,hB,hh⟩ := d.packet e
  refine ⟨B,hB,hh,?_,fun _ => hB.frequency d.form a.lower⟩
  by_contra! h
  apply d.nonconstant a
  intro x
  rw [← hh]
  exact B.weight_congr fun v hv => by simp [h v hv,wave]
end
end PolarHeat.Harmonic
