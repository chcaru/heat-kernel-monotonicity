/-
Compute a metric contraction in a Euclidean resolving family and compare with half the dimension.
-/
import PolarHeat.HeatPhase

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

lemma Resolves.cross (ha : Resolves (innerSL ℝ) a) (G B : Form E) :
    Geometry.pair G B = ∑ i, B (a i) (G.inverse (innerSL ℝ (a i))) := by
  let C := B.bilinearComp (ContinuousLinearMap.id ℝ E) (G.inverse.comp (innerSL ℝ))
  have hp : Positive (innerSL ℝ : Form E) :=
    ⟨fun u v => real_inner_comm v u,fun _ hu => real_inner_self_pos.mpr hu⟩
  have hv (v : E) : (innerSL ℝ : Form E).inverse (innerSL ℝ v) = v :=
    hp.invertible.inverse_apply_eq.mpr rfl
  have hh := ha.pair hp C
  simp only [Geometry.pair,hv] at hh
  exact hh

lemma Resolves.half (ha : Resolves (innerSL ℝ) a) :
    halfDim E = ∑ i, (1/2:ℝ) * ⟪a i,a i⟫ := by
  have h := excess_zero (g := fun _ : E => innerSL ℝ) rfl
  rw [excess,Geometry.delta,ha.cross] at h
  have hp : Positive (innerSL ℝ : Form E) :=
    ⟨fun u v => real_inner_comm v u,fun _ hu => real_inner_self_pos.mpr hu⟩
  have hv (v : E) : (innerSL ℝ : Form E).inverse (innerSL ℝ v) = v :=
    hp.invertible.inverse_apply_eq.mpr rfl
  simp only [hv,cov_apply,heatPhase_second,heatPhase_first,map_zero,smul_zero,_root_.zero_apply,
    mul_zero,sub_zero] at h
  exact (sub_eq_zero.mp h).symm
end
end PolarHeat.Geometry
