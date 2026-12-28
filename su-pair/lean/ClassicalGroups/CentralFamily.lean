/-
The classical SU(n) heat kernel in logarithmic time and centered angle coordinates.
-/
import ClassicalGroups.CenterAngles

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def time (t s : ℝ) := exp (log t+s)

theorem time_pos (t s : ℝ) : 0 < time t s := exp_pos _

theorem time_zero (ht : 0 < t) : time t 0 = t := by simp [time,exp_log ht]

theorem dtime (t s : ℝ) : HasDerivAt (time t) (time t s) s := by
  simpa [time] using! ((hasDerivAt_id' s).const_add (log t)).exp

theorem time_smooth (t : ℝ) : ContDiff ℝ ∞ (time t) := by unfold time;fun_prop

def heat (b : Fin n) (t : ℝ) : Family n where
  val z := plane b 1 (time t z.1) (center z.2)
  symm p z := by rw [show (perm p z).2 = z.2 ∘ p.symm from rfl,show (perm p z).1 = z.1 from rfl,
      center_perm,plane_sym b 1 (time t z.1) _ p.symm]
  shift r z := by
    change plane b 1 (time t (z.1 + r • (0:ℝ))) (center (z.2 + r • (1:Vec n))) = _
    rw [smul_zero,add_zero,center_add,center_mul,center_const (Fin.pos b),smul_zero,add_zero]
  smooth := by
    let g := fun z : E n => (time t z.1,root n 1 • point (center z.2))
    have hh : ContDiff ℝ ∞ g :=
      ((time_smooth t).comp contDiff_fst).prodMk
        ((contDiff_const (c := root n 1)).smul ((smooth_point n).comp ((center_smooth n).comp contDiff_snd)))
    rw [contDiff_iff_contDiffAt]
    intro z
    exact Complex.reCLM.contDiff.contDiffAt.comp z
      ((MatrixHeat.joint_smooth (Fin.pos b) (g z) (time_pos _ _)).comp z hh.contDiffAt)

theorem heat_val (b : Fin n) (t : ℝ) (z : E n) :
    (heat b t).val z = Weyl.density (time t z.1) (atPoint b z.2) := by
  change plane b 1 (time t z.1) (center z.2) = _
  rw [plane,← atPoint_val b,MatrixHeat.field_value _ (time_pos _ _),Complex.ofReal_re]

theorem heat_line (b : Fin n) (t : ℝ) (z : E n) (x : Vec n) (r : ℝ) :
    (heat b t).val (z+r • ((0:ℝ),x)) =
      space (Fin.pos b) (time t z.1) (atPoint b z.2) (r • generator (center x)) := by
  rw [heat_val,space]
  simp only [Prod.fst_add,Prod.smul_fst,smul_zero,add_zero,Prod.snd_add,Prod.smul_snd]
  have he : (atPoint b z.2).val * NormedSpace.exp (r • generator (center x)) =
      (atPoint b (z.2 + r • x)).val := by
    change point _ * _ = point _
    rw [← generator_smul,exponential,angle,angle,center_add,center_mul,← add_assoc,point_add _ (r • center x)]
  rw [he,MatrixHeat.field_value _ (time_pos _ _),Complex.ofReal_re]


theorem D2_line {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (z v : E n) :
    iteratedDeriv 2 (fun r : ℝ => f (z+r • v)) 0 = D v (D v f) z := by
  have he : deriv (fun r : ℝ => f (z+r • v)) = fun r => D v f (z + r • v) :=
    funext fun x => (d_line (diff hf) z v x).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  exact (D_line (smooth_D hf v) _ _).deriv

theorem diagonal_heat (b : Fin n) (t : ℝ) (z : E n) (i : Fin n) :
    D (column i) ((heat b t).G i) z =
      second (space (Fin.pos b) (time t z.1) (atPoint b z.2)) 0
        (generator (center (ei i))) (generator (center (ei i))) := by
  rw [Family.G,← D2_line (heat b t).smooth]
  simp only [column,heat_line]
  exact second_line (space_smooth _ (time_pos _ _) _) _
end
end HeatKernel.FirstFoot.Branches
