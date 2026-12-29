/-
Metric root rotations yield invariance under the simple orthogonal reflections. Compact charts force full rank.
-/
import PolarHeat.MetricRoots
import PolarHeat.SpectralMinimum
import PolarHeat.FlatCompact

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


variable [CompactSpace X]

lemma onto_isometry {f : X → X} (h : Isometry f) : Function.Surjective f := by
  intro x
  have hi (j : ℕ) : Isometry f^[j] := by
    induction j with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  obtain ⟨y,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => f^[n] x) (fun _ => Set.mem_univ _)
  let u := fun i => f^[φ (i+1)-φ i] x
  have hu : Tendsto u atTop (𝓝 x) := by
    have hd := (ht.comp (tendsto_add_atTop_nat 1)).dist ht
    rw [dist_self] at hd
    refine tendsto_iff_dist_tendsto_zero.mpr (hd.congr' (Eventually.of_forall ?_))
    intro i
    change dist (f^[φ (i+1)] x) (f^[φ i] x) = dist (u i) x
    rw [← (hi (φ i)).dist_eq (u i) x]
    unfold u
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le (hφ.monotone (Nat.le_succ i))]
  apply h.isClosedEmbedding.isClosed_range.mem_of_tendsto hu
  exact Eventually.of_forall fun i => by
    have hh : φ i < φ (i+1) := hφ (Nat.lt_succ_self i)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show φ (i+1)-φ i ≠ 0 by omega)
    exact ⟨f^[j] x,by unfold u;rw [hj,Function.iterate_succ_apply']⟩

namespace MetricRoots
variable (g : MetricRoots X R L)
include g

lemma invariant (h : Canonical K) (q : CentralForm R L) (i : ι) {t : ℝ} (ht : 0 < t) (x : V) :
    onFlat g.T K t (Harmonic.reflect (R i).a x) = onFlat g.T K t x := by
  obtain ⟨u,-,hi,-,hp,-,hu⟩ := (g.rot i).orbit
  let e : X ≃ᵢ X := ⟨Equiv.ofBijective (u 1) ⟨(hi 1).injective,onto_isometry (hi 1)⟩,hi 1⟩
  have he : (Mirror.mk (axis R i) 0).linear = Harmonic.reflect (R i).a := by
    ext1 v
    have h₀ : ‖(R i).a‖ ≠ 0 := norm_ne_zero_iff.mpr (q.nonzero i)
    have h₁ : 0 ≤ (‖(R i).a‖^2)⁻¹ := by positivity
    rw [Harmonic.reflect,Mirror.linear_eq,Mirror.linear_eq]
    simp only [axis,real_inner_smul_left,norm_smul,smul_smul,
      Real.norm_of_nonneg h₁]
    congr 2
    field_simp
  have ha := h.invariant e t ht g.T.pole (g.T.chart x)
  change K t (u 1 g.T.pole) (u 1 (g.T.chart x)) = _ at ha
  rw [hp,hu,he] at ha
  exact ha


lemma full [FiniteDimensional ℝ V] [DiscreteTopology L] : IsZLattice ℝ L := by
  have hc := compact_cell g.T.mem
  have he : proj L '' {x | InCell L x} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl,hx⟩ := short_lift y
    exact ⟨x,hx,rfl⟩
  haveI : CompactSpace (Flat L) := by
    refine ⟨?_⟩
    rw [← he]
    exact hc.compact.image (QuotientAddGroup.continuous_mk)
  exact full_of_compact

omit [CompactSpace X] in
lemma dimensions : ∃ n, Harmonic.Natural R n := by
  let J := g.D.J
  letI := J.normed
  letI := J.inner
  exact ⟨fun i => Module.finrank ℝ (J.root i),J.rank⟩

end MetricRoots
end
end PolarHeat
