/-
Pass from the angular order to every isometric interval for the
intrinsic Riemannian distance. No differentiability of the segment
is assumed in this direction.
-/
import SmallRanks.NoPlateaus
import SmallRanks.Shape
import MetricHeat
import Mathlib.Topology.Order.ProjIcc

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat

variable {n d : ℕ} {B : Fin d → Mat n} {h : Axes B} {γ : ℝ → SU n} {R t : ℝ}

theorem Straight.strict (hg : Straight h γ R) (hn : 2 ≤ n) (hs : n ≤ 3)
    (ht : 0 < t) (hR : 0 < R) :
    StrictAntiOn (fun s => heat t (γ 0) (γ s)) (Set.Icc 0 R) := by
  obtain ⟨U,u,hz,hw,_,hp,he⟩ := hg.shape (by omega) hR
  have hh (r) (hr : r ∈ Set.Icc 0 R) :
      heat t (γ 0) (γ r) = density t (diagonalRay u hz (r/R)) := by
    exact density_conjugate (by omega) ht _ _ U ((view_eq _ _).mp (he r hr))
  have hy (a) (ha : a ∈ Set.Icc 0 R) : a/R ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 hR.le,(div_le_one hR).mpr ha.2⟩
  intro r hr s hr' hrs
  exact (hh s hr').trans_lt ((ray_strict hn hs ht hz hw hp (hy r hr)
    (hy s hr') (div_lt_div_of_pos_right hrs hR)).trans_eq (hh r hr).symm)

def UnitInterval (h : Axes B) (R : ℝ) (γ : ℝ → SU n) : Prop :=
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  Isometry (fun s : Set.Icc (0:ℝ) R => γ s.val)

theorem UnitInterval.dist (hg : UnitInterval h R γ)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ R) :
    h.space.dist (γ r) (γ s) = s-r := by
  letI := h.space.toPseudoMetricSpace
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  have hh := (show Isometry (fun u : Set.Icc (0:ℝ) R => γ u.val) from hg).dist_eq
    ⟨r,hr,hrs.trans hs⟩ ⟨s,hr.trans hrs,hs⟩
  rw [Subtype.dist_eq,Real.dist_eq] at hh
  exact hh.trans ((abs_sub_comm r s).trans (abs_of_nonneg (sub_nonneg.mpr hrs)))

theorem UnitInterval.restrict (hg : UnitInterval h R γ) (hR : 0 < R) :
    ∃ f, Straight h f R ∧ ∀ s ∈ Set.Icc 0 R, f s = γ s := by
  letI := h.space.toPseudoMetricSpace
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  let F := fun u : Set.Icc (0:ℝ) R => γ u.val
  let f := Set.IccExtend hR.le F
  have hf (s) (hs : s ∈ Set.Icc 0 R) : f s = γ s :=
    Set.IccExtend_of_mem _ F hs
  refine ⟨f,⟨(show Isometry F from hg).continuous.Icc_extend' (h := hR.le),?_⟩,hf⟩
  intro r s hr hrs hs
  rw [hf r ⟨hr,hrs.trans hs⟩,hf s ⟨hr.trans hrs,hs⟩]
  exact hg.dist hr hrs hs

theorem strict (hn : 2 ≤ n) (hs : n ≤ 3) (ht : 0 < t) (h : Axes B)
    (a : SU n) (hR : 0 < R) (h0 : γ 0 = a) (hg : UnitInterval h R γ) :
    StrictAntiOn (fun s => heat t a (γ s)) (Set.Icc 0 R) := by
  obtain ⟨f,hf,he⟩ := hg.restrict hR
  intro r hr s hr' hrs
  have hh := hf.strict hn hs ht hR hr hr' hrs
  simpa only [he 0 ⟨le_rfl,hR.le⟩,h0,he r hr,he s hr'] using hh

theorem decreasing (hn : 2 ≤ n) (hs : n ≤ 3) (ht : 0 < t) (h : Axes B) (a : SU n) :
    Decreasing h a (heat t a) := fun _ hR _ h0 hg => (strict hn hs ht h a hR h0 hg.2).antitoneOn

end
end HeatKernel.FirstFoot.SmallRanks
