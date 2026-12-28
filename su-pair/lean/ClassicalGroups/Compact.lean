/-
Compactness and Haar probability in the topology of the defining
representation. We use right translations in the proof of Green's identity.
-/
import ClassicalGroups.Embedding

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory MeasureTheory.Measure

variable {T : Anti E}

scoped instance groupTopology : TopologicalSpace (↥(group T)) :=
  TopologicalSpace.induced rep inferInstance

theorem rep_embedding : Topology.IsEmbedding (rep (T := T)) :=
  Topology.IsEmbedding.induced rep_injective

@[fun_prop] theorem rep_continuous : Continuous (rep (T := T)) := rep_embedding.continuous

scoped instance : T2Space (↥(group T)) := rep_embedding.t2Space

variable [FiniteDimensional ℂ E]

scoped instance : SecondCountableTopology (↥(group T)) := rep_embedding.secondCountableTopology

scoped instance : IsTopologicalGroup (↥(group T)) where
  continuous_mul := rep_embedding.isInducing.continuous_iff.mpr
    ((rep_continuous.comp continuous_fst).mul (rep_continuous.comp continuous_snd))
  continuous_inv := rep_embedding.isInducing.continuous_iff.mpr (by
    simp only [Function.comp_def,rep_inv]
    exact rep_continuous.star)

theorem twist_cont (T : Anti E) : Continuous T.twist := by
  let f : Op E →ₗ[ℝ] Op E := ⟨⟨T.twist,T.twist_add⟩,T.twist_real⟩
  exact f.continuous_of_finiteDimensional

theorem rep_closed : IsClosed (Set.range (rep (T := T))) := by
  have he : Set.range (rep (T := T)) =
      {A | star A * A = 1} ∩ ({A | A * star A = 1} ∩
      ({A | T.twist A = A} ∩ {A | A.det = 1})) :=
    Set.ext fun _ => rep_range _
  rw [he]
  exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
    ((isClosed_eq (continuous_id.mul continuous_id.star) continuous_const).inter
      ((isClosed_eq (twist_cont T) continuous_id).inter
        (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)))

scoped instance groupCompact : CompactSpace (↥(group T)) := by
  constructor
  rw [rep_embedding.isCompact_iff,Set.image_univ]
  refine (isCompact_closedBall (0 : Op E) 1).of_isClosed_subset rep_closed ?_
  rintro _ ⟨P,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (rep P).opNorm_le_bound zero_le_one fun x => by rw [rep_norm,one_mul]

scoped instance groupMeasurable : MeasurableSpace (↥(group T)) := borel _
scoped instance : BorelSpace (↥(group T)) := ⟨rfl⟩

def probability (T : Anti E) : Measure (↥(group T)) := haarMeasure ⊤

instance : IsProbabilityMeasure (probability T) :=
  ⟨haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (↥(group T))))⟩

instance : IsHaarMeasure (probability T) := isHaarMeasure_haarMeasure _

instance : IsMulRightInvariant (probability T) := by
  constructor
  intro g
  let μ := (probability T).map (· * g)
  have hm : IsProbabilityMeasure μ := isProbabilityMeasure_map
    (continuous_id.mul (continuous_const (y := g))).aemeasurable
  have hu : μ (⊤ : TopologicalSpace.PositiveCompacts (↥(group T))) = 1 := measure_univ
  exact (haarMeasure_unique μ ⊤).trans (by rw [hu,one_smul]; rfl)

theorem integrable_prob {D : Type*} [NormedAddCommGroup D] {f : group T → D} (hf : Continuous f) :
    Integrable f (probability T) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
end Polar
end
end HeatKernel.ClassicalGroups
