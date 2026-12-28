/-
Global equivariant trace-level equivalence for SO(N) and compact Sp(r).
-/
import ClassicalGroups.PolarLevelAction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Polar
noncomputable section

open Matching FirstFoot.MetricHeat
open scoped ComplexConjugate InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : Anti E}


namespace Model

variable (M : Model E)

/-- The smooth level-matching assertion for every rank and every positive time.
The isotopy fixes every involution, including points on singular strata. -/
theorem trace_levels {t : ℝ} (ht : 0 < t) :
    LevelMatch rep {P : M.El | P * P = 1}
      (fun P => (tr (rep P)).re) (M.heat t 1) := by
  obtain ⟨H,hH,e⟩ := M.spatial ht
  have hs := hH.of_le (show (∞:WithTop ℕ∞) ≤ ⊤ from le_top)
  let F := realTr (E := E)
  have hf (s : ℝ) : ContDiff ℝ ∞ (Scene.mix F H s) :=
    (contDiff_const.mul F.contDiff).add (contDiff_const.mul hs)
  have hv (s : ℝ) (P : M.El) : Scene.mix F H s (rep P) = M.deform t s P := by
    rw [Scene.mix,e]
    rfl
  refine (embedded M.T).matching F.contDiff hs (fun _ => rfl) e ?_ (M.conj_heat ht)
    M.r M.multi (fun x _ => M.multi_le x) ?_ ?_ ?_
  · intro g x
    simp only [rep_mul,conj_trace]
  · intro s h x hx y hy
    change M.deform t s x = M.deform t s y ↔ M.multi x = M.multi y
    rw [eq_iff_le_not_lt,eq_iff_le_not_lt,← not_lt,← not_lt, M.path_order ht h hx hy,
      M.path_order ht h hy hx]
  · intro s h P
    exact (differential_critical (hf s) (hv s) P).trans (M.path_critical ht h P)
  · intro s h P hp
    refine Eventually.of_forall fun X hx => off_exponential hp X.property ?_
    exact (((M.path_normal ht h hp).radical hp).mp
      (differential_radical (hf s) (hv s) hx)).2

end Model
end
end HeatKernel.ClassicalGroups.Polar
