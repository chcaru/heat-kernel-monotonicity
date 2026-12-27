/-
A nonempty set of positive times admits a common rising interval
if and only if its infimum is positive. It is even enough to ask
for one pair of distances with a weak increase at all those times.
-/
import CommonRay.Varadhan
import CommonRay.Arc

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open MetricHeat Geometric
variable {d : ℕ} {B : Fin d → Mat n} {E : Set ℝ}

def Shared (h : Axes B) (a : SU n) (E : Set ℝ) : Prop :=
  ∃ (γ : ℝ → SU n) (R : ℝ), γ 0 = a ∧ h.Segment γ R ∧
    ∃ b ∈ Set.Ioo (0:ℝ) R, ∀ t ∈ E, StrictMonoOn (fun s => heat t a (γ s)) (Set.Icc b R)

def Reversed (h : Axes B) (a : SU n) (E : Set ℝ) : Prop :=
  ∃ x y, h.space.dist a x < h.space.dist a y ∧ ∀ t ∈ E, heat t a x ≤ heat t a y

theorem pair_forces (hn : 0 < n) (h : Axes B) (a : SU n) (he : E.Nonempty)
    (hp : E ⊆ Set.Ioi 0) (hr : Reversed h a E) : 0 < sInf E := by
  obtain ⟨x,y,hd,hy⟩ := hr
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (earlier hn h a x y hd)
  refine hδ.trans_le (le_csInf he (fun t ht => ?_))
  exact le_of_not_gt fun ht' => (hy t ht).not_gt (hh ⟨hp ht,ht'⟩)

theorem shared_forces (hn : 0 < n) (h : Axes B) (a : SU n) (he : E.Nonempty)
    (hp : E ⊆ Set.Ioi 0) (hr : Shared h a E) : 0 < sInf E := by
  obtain ⟨γ,R,h0,hg,b,hb,hm⟩ := hr
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ordered_pair hn h a h0 hg hb.1.le hb.2 le_rfl)
  refine hδ.trans_le (le_csInf he (fun t ht => ?_))
  have hi := hm t ht (Set.left_mem_Icc.mpr hb.2.le) (Set.right_mem_Icc.mpr hb.2.le) hb.2
  exact le_of_not_gt fun ht' => hi.not_ge (hh ⟨hp ht,ht'⟩).le

theorem infimum (hn : 4 ≤ n) (h : Axes B) (a : SU n)
    (hp : E ⊆ Set.Ioi 0) (he : 0 < sInf E) : Shared h a E ∧ Reversed h a E := by
  obtain ⟨X,hX,_,_,_,_,b,hb,_,_,hr⟩ := common hn he h
  obtain ⟨h0,hg,hd,hm⟩ := hr a
  let R := √(cost X)
  let γ := arc a X hX
  have hu (t) (ht : t ∈ E) := (hm t (csInf_le (show BddBelow E from
    ⟨0,fun _ hh => (hp hh : (0:ℝ) < _).le⟩) ht)).2
  refine ⟨⟨γ,R,h0,hg,b,hb,hu⟩,γ b,γ R,?_,fun t ht => ?_⟩
  · have h₁ := hd 0 b le_rfl hb.1.le hb.2.le
    have h₂ := hd 0 R le_rfl (hb.1.trans hb.2).le le_rfl
    rw [h0,sub_zero] at h₁ h₂
    exact h₁.trans_lt (hb.2.trans_eq h₂.symm)
  exact (hu t ht (Set.left_mem_Icc.mpr hb.2.le) (Set.right_mem_Icc.mpr hb.2.le) hb.2).le

theorem criterion (hn : 4 ≤ n) (h : Axes B) (a : SU n) (he : E.Nonempty)
    (hp : E ⊆ Set.Ioi 0) : Shared h a E ↔ 0 < sInf E :=
  ⟨shared_forces (by omega) h a he hp,fun hi => (infimum hn h a hp hi).1⟩

theorem pair_criterion (hn : 4 ≤ n) (h : Axes B) (a : SU n) (he : E.Nonempty)
    (hp : E ⊆ Set.Ioi 0) : Reversed h a E ↔ 0 < sInf E :=
  ⟨pair_forces (by omega) h a he hp,fun hi => (infimum hn h a hp hi).2⟩

end
end HeatKernel.FirstFoot.CommonRay
