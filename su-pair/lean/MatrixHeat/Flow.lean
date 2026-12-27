/-
Unconditional construction of the classical group solution. The
joint regularity in time and space implies continuity of the right
hand side without any appeal to the geometric heat kernel.
-/
import MatrixHeat.Block

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric
open scoped ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

def joint (hn : 0 < n) (p : ℝ × Mat n) : ℂ := field hn p.1 p.2

theorem joint_smooth (hn : 0 < n) (p : ℝ × Mat n) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (joint hn) p := by
  let a := fun p : ℝ × Mat n => ((p.1:ℂ),p.2)
  have ha : ContDiff ℝ ∞ a :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact ((kernel_smooth hn (a p) hp).restrict_scalars ℝ).comp p ha.contDiffAt

theorem extend (hn : 0 < n) (ht : 0 < t) :
    Extension (density t) (field hn t) := by
  refine ⟨?_,field_value hn ht,density_conjugate hn ht⟩
  rw [contDiff_iff_contDiffAt]
  intro M
  simpa using contDiffAt_infty.mp (((field_smooth hn ht).restrict_scalars ℝ).contDiffAt (x := M)) 2

theorem field_time (hn : 0 < n) (b : Fin n) (ht : 0 < t) (g : SU n) :
    laplace b (field hn t) g.val = fderiv ℝ (joint hn) (t,g.val) ((1:ℝ),(0:Mat n)) := by
  have hd := ((joint_smooth hn (t,g.val) ht).differentiableAt (by simp)).hasFDerivAt
  have he := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t g.val))
  exact (field_heat hn b ht g).unique he

def insertGroup (p : ℝ × SU n) := (p.1,p.2.val)

theorem insert_cont : Continuous (insertGroup (n := n)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem field_flow (hn : 0 < n) (b : Fin n) : Flow b density (field hn) := by
  refine ⟨fun _ h => extend hn h,?_,?_⟩
  · have he : ContinuousOn (fun p : ℝ × SU n =>
        fderiv ℝ (joint hn) (insertGroup p) ((1:ℝ),(0:Mat n))) (Set.Ioi 0 ×ˢ Set.univ) := by
      intro p hp
      have hc := (joint_smooth hn (insertGroup p) hp.1).continuousAt_fderiv (by simp)
      exact ((hc.comp insert_cont.continuousAt).clm_apply continuousAt_const).continuousWithinAt
    exact he.congr fun p hp => field_time hn b hp.1 p.2
  · intro s hs g
    refine (field_heat hn b hs g).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    exact (field_value hn ht g).symm

theorem classical (hn : 0 < n) {ι : Type} [Fintype ι] {B : ι → Mat n} (h : Frame B) :
    ClassicalFlow h density := by
  let b : Fin n := ⟨0,hn⟩
  have hf := field_flow hn b
  refine ⟨fun _ ht => ⟨_,(extend hn ht).smooth,(extend hn ht).values⟩,
    fun _ ht => (extend hn ht).central,
    hf.continuous.congr (fun p hp => h.operator_eq b (extend hn hp.1) p.2),?_⟩
  intro s hs g
  rw [h.operator_eq b (extend hn hs)]
  exact hf.heat s hs g

end
end HeatKernel.FirstFoot.MatrixHeat
