/-
Analyticity along the exponential excludes a plateau. A nontrivial
segment cannot return to the heat value at the pole.
-/
import SmallRanks.Strict
import SmallRanks.Ordering

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians

variable {n : ℕ} {u : Vec n} {t : ℝ}

def diagonalRay (u : Vec n) (hu : ∑ i, u i = 0) (s : ℝ) : SU n :=
  diag (s • u) (sum_smul_zero hu s)

theorem continuous_diagonal (hu : ∑ i, u i = 0) : Continuous (diagonalRay u hu) :=
  (point_cont.comp (continuous_id.smul continuous_const)).subtype_mk _

theorem diagonal_zero (hu : ∑ i, u i = 0) : diagonalRay u hu 0 = 1 := by
  apply Subtype.ext
  change point ((0:ℝ) • u) = 1
  rw [zero_smul,point_zero]

theorem diagonal_one (hu : ∑ i, u i = 0) : diagonalRay u hu 1 = diag u hu := by
  apply Subtype.ext
  change point ((1:ℝ) • u) = point u
  rw [one_smul]

theorem analytic_diagonal (hn : 0 < n) (ht : 0 < t) (hu : ∑ i, u i = 0) :
    AnalyticOnNhd ℝ (fun s => (density t (diagonalRay u hu s):ℂ)) Set.univ := by
  have hT : Geometric.Tangent (generator u) := ⟨skew _,traceless.mpr hu⟩
  have he (s : ℝ) : (1:SU n) * ray (generator u) hT.path s = diagonalRay u hu s := by
    rw [one_mul]
    apply Subtype.ext
    change NormedSpace.exp (s • generator u) = point (s • u)
    rw [← generator_smul,exponential]
  simpa only [he] using analytic_path hn ht (1:SU n) (generator u) hT.path

theorem ray_strict (hn : 2 ≤ n) (hs : n ≤ 3) (ht : 0 < t) (hu : ∑ i, u i = 0)
    (hw : Width u) (hne : point u ≠ 1) :
    StrictAntiOn (fun s => density t (diagonalRay u hu s)) (Set.Icc (0:ℝ) 1) := by
  let f := fun s => density t (diagonalRay u hu s)
  have hm : AntitoneOn f (Set.Icc (0:ℝ) 1) := ordered hn hs ht hu hw hu
  intro r hr s hs' hrs
  refine lt_of_le_of_ne (hm hr hs' hrs.le) fun e => ?_
  obtain ⟨c,hc,hc'⟩ := exists_between hrs
  have he : (fun s => (f s:ℂ)) =ᶠ[𝓝 c] fun _ => (f r:ℂ) := by
    filter_upwards [Ioo_mem_nhds hc hc'] with a ha
    have hv : a ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.trans ha.1.le,ha.2.le.trans hs'.2⟩
    exact congrArg Complex.ofReal (le_antisymm (hm hr hv ha.1.le)
      (e.symm.le.trans (hm hv hs' ha.2.le)))
  have ha := (analytic_diagonal (by omega) ht hu).eq_of_eventuallyEq analyticOnNhd_const he
  have hh := Complex.ofReal_injective ((congrFun ha 1).trans (congrFun ha 0).symm)
  rw [diagonal_one,diagonal_zero] at hh
  exact (peak_strict (b := diag u hu) (by omega) ht
    (fun h => hne (congrArg Subtype.val h))).ne hh

end
end HeatKernel.FirstFoot.SmallRanks
