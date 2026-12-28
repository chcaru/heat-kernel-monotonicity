/-
Equivariant smooth level equivalence with the real trace on SU(3), fixing both minima and the saddle orbit.
-/
import ClassicalGroups.PathMiddle

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


theorem path_radical (ht : 0 < t) (hs : s ∈ Scene.segment) (hp : stationary t P)
    (X : alg) (h : grad2 (W t s) P X = 0) : radical t P X.val := by
  have hv : grad2 (W t s) P X X = 0 := DFunLike.congr_fun h X
  rcases (critical ht P).mp hp with rfl|hm|hm
  · by_cases hn : X.val = 0
    · rw [hn]; exact radical_zero _ _
    exact ((grad2_pole ht hs X hn).ne hv).elim
  · rw [minimum_radical ht hm]
    exact by_contra fun hn => (grad2_min ht hs hm X hn).ne' hv
  refine clean_middle ht hs hm X.property fun Y hy => ?_
  exact (grad2_at ht hp s X ⟨Y,hy⟩).symm.trans (DFunLike.congr_fun h ⟨Y,hy⟩)

theorem conjugate_orbit (g P : SU 3) : orbit (g*P*g⁻¹) P := by
  let U : unitary (Mat 3) := ⟨g.val,(Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩
  refine ⟨U,?_⟩
  change g.val * P.val * star g.val * g.val = g.val * P.val
  rw [mul_assoc,show star g.val * g.val = 1 from U.property.1,mul_one]

/-- At every positive time the level equivalence on SU(3) fixes the full critical
set pointwise throughout a smooth conjugation-equivariant isotopy. -/
theorem trace_levels (ht : 0 < t) :
    LevelMatch Subtype.val {P : SU 3 | stationary t P}
      (fun P => P.val.trace.re) (density t) := by
  refine embedded.matching realTrace.contDiff (K_smooth ht) (fun _ => rfl) (K_value ht)
    (fun g x => (conjugate_orbit g x).realTrace_eq)
    (fun g x => (conjugate_orbit g x).value ht) 2 label (fun P _ => label_le P)
    (fun _ hs _ hp _ hq => equal_labels ht hs hp hq) (fun _ hs => path_critical ht hs) ?_
  intro s hs P hp
  have ht' := (MetricHeat.directions 3).subtypeL.continuous.tendsto 0
  rw [map_zero] at ht'
  filter_upwards [ht'.eventually (straighten ht hp)] with X hx h
  obtain ⟨Q,e,hq⟩ := hx.2.2.mpr (path_radical ht hs hp X h)
  exact ⟨Q,hq,e⟩
end
end HeatKernel.FirstFoot.Triangle
