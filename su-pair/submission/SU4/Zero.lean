/-
The minimum lies strictly between the two faces, even at v = 0.
Extend these strict tests locally to allow a two-sided derivative at v = 1.
-/
import SU4.Sign

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def rayEnd : Set ℝ := Set.Icc (39/40) 1
def unit : Set ℝ := Set.Icc 0 1
def Good (v : ℝ) : Prop :=
  v ∈ zone ∧ Z v (39/40) < 0 ∧ 0 < Z v (199/200) ∧ ∀ s ∈ rayEnd, 1/6 < Zs v s

variable {v s : ℝ}

theorem param_anti (hs : s ∈ rayEnd) : StrictAntiOn (fun x => Z x s) unit := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun v hv => (Z_param (strip_mem hv) s).continuousAt.continuousWithinAt
  intro v hv
  have hh : v ∈ unit := interior_subset hv
  have hv' : 0 < v := by rw [interior_Icc] at hv; exact hv.1
  rw [(Z_param (strip_mem hh) s).deriv]
  exact mul_neg_of_neg_of_pos (lt_trans (cross hh hs) (by norm_num)) (by positivity)

theorem good (hv : v ∈ unit) : Good v := by
  have ha := (param_anti (by norm_num [rayEnd] : (39/40:ℝ) ∈ rayEnd)).antitoneOn
  have hb := (param_anti (by norm_num [rayEnd] : (199/200:ℝ) ∈ rayEnd)).antitoneOn
  exact ⟨strip_mem hv,(ha (by norm_num [unit]) hv hv.1).trans_lt left_at_zero,
    lt_trans (by norm_num) (right_at_one.trans_le (hb hv (by norm_num [unit]) hv.2)),
    fun _ hs => curvature hv hs⟩

lemma joint (hv : v ∈ zone) (s : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Zs z.1 z.2) (v,s) :=
  Zs_joint.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hv,Set.mem_univ s⟩)

lemma good_near (hv : Good v) : ∀ᶠ w in 𝓝 v, Good w := by
  let E := {z : ℝ × ℝ | 1/6 < Zs z.1 z.2}
  have ht : ({v} : Set ℝ) ×ˢ rayEnd ⊆ _root_.interior E := by
    rintro ⟨w,s⟩ ⟨hw,hs⟩
    have e : w = v := Set.mem_singleton_iff.mp hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr
      ((joint hv.1 s).eventually (lt_mem_nhds (hv.2.2.2 s hs)))
  obtain ⟨A,B,ha,_,hu,hb,hh⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior ht
  have h₁ := (Z_param hv.1 (39/40)).continuousAt.eventually (gt_mem_nhds hv.2.1)
  have h₂ := (Z_param hv.1 (199/200)).continuousAt.eventually (lt_mem_nhds hv.2.2.1)
  have h₃ : ∀ᶠ w in 𝓝 v, w ∈ A := ha.mem_nhds (hu (Set.mem_singleton v))
  have h₄ : ∀ᶠ w in 𝓝 v, w ∈ zone := isOpen_Ioo.mem_nhds hv.1
  filter_upwards [h₁,h₂,h₃,h₄] with w h₁' h₂' h₃' h₄'
  exact ⟨h₄',h₁',h₂',fun s hs => show (w,s) ∈ E from interior_subset (hh ⟨h₃',hb hs⟩)⟩

lemma space_mono (hv : Good v) : StrictMonoOn (Z v) rayEnd := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun s _ => (Z_space hv.1 s).continuousAt.continuousWithinAt
  intro x hx
  rw [(Z_space hv.1 x).deriv]
  exact lt_trans (by norm_num) (hv.2.2.2 x (interior_subset hx))

lemma exists_zero (hv : Good v) : ∃ s ∈ Set.Ioo (39/40) (199/200), Z v s = 0 := by
  have hc : Continuous (Z v) :=
    continuous_iff_continuousAt.mpr fun s => (Z_space hv.1 s).continuousAt
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc (f := Z v)
    (by norm_num : (39/40:ℝ) ≤ 199/200) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hv.2.1.le,hv.2.2.1.le⟩)
  refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,h⟩
  · intro e
    rw [← e] at h
    exact hv.2.1.ne h
  · intro e
    rw [e] at h
    exact hv.2.2.1.ne' h

open Classical in
def root (v : ℝ) := if h : Good v then (exists_zero h).choose else 0

lemma location (hv : Good v) : root v ∈ Set.Ioo (39/40) (199/200) ∧ Z v (root v) = 0 := by
  rw [root,dif_pos hv]
  exact (exists_zero hv).choose_spec

theorem on_ray (hv : Good v) : root v ∈ rayEnd :=
  ⟨(location hv).1.1.le,(location hv).1.2.le.trans (by norm_num)⟩

theorem root_strict : StrictMonoOn root unit := by
  intro v hv w hw h
  have a := good hv
  have b := good hw
  apply ((space_mono b).lt_iff_lt (on_ray a) (on_ray b)).mp
  rw [(location b).2,← (location a).2]
  exact param_anti (on_ray a) hv hw h

end
end HeatKernel.FirstFoot.Witness
