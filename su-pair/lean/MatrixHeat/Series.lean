/-
A joint smooth extension to complex time of positive real part and
arbitrary complex matrices. The restriction to real time and special
unitary matrices is the real Weyl density.
-/
import MatrixHeat.Terms
import MatrixHeat.Evaluation
import MatrixHeat.Normal

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Lattice (Fiber)
open scoped ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem neighborhood (hn : 0 < n) (p : Space n) (hp : 0 < p.1.re) (h : ℤ) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : Fiber n h → ℝ, Summable w ∧
      ∀ m : Fiber n h, ∀ q ∈ Metric.ball p r, ‖term hn m.val q‖ ≤ w m := by
  let a := p.1.re/2
  let b := p.1.re+1
  let B := gauge p.2*n+1
  have ha : 0 < a := half_pos hp
  have hr : Continuous (fun q : Space n => q.1.re) := Complex.continuous_re.comp continuous_fst
  have hg : Continuous (fun q : Space n => gauge q.2*n) :=
    (gauge_cont.comp continuous_snd).mul continuous_const
  have hh : ∀ᶠ q : Space n in 𝓝 p, a < q.1.re ∧ q.1.re < b ∧ gauge q.2*n < B :=
    (hr.continuousAt.eventually (lt_mem_nhds (show a < p.1.re from half_lt_self hp))).and
      ((hr.continuousAt.eventually (gt_mem_nhds (show p.1.re < b from lt_add_one _))).and
        (hg.continuousAt.eventually (gt_mem_nhds (show gauge p.2*n < B from lt_add_one _))))
  obtain ⟨r,hr',hh'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨r,hr',_,(weight_sum (n := n) (half_pos ha) h).norm.mul_left (factor n h a b B),?_⟩
  intro m q hq
  obtain ⟨h1,h2,h3⟩ := hh' hq
  have hu := term_bound hn m.val q ha h1.le h2.le h3.le
  rw [m.property] at hu
  exact hu

theorem term_summable (hn : 0 < n) (p : Space n) (hp : 0 < p.1.re) (h : ℤ) :
    Summable (fun m : Fiber n h => term hn m.val p) := by
  obtain ⟨_,hr,w,hw,hb⟩ := neighborhood hn p hp h
  exact .of_norm_bounded hw (fun m => hb m p (Metric.mem_ball_self hr))

theorem part_smooth (hn : 0 < n) (p : Space n) (hp : 0 < p.1.re) (h : ℤ) :
    ContDiffAt ℂ ∞ (part hn h) p := by
  obtain ⟨_,hr,w,hw,hb⟩ := neighborhood hn p hp h
  exact contDiffAt_infty.mpr (normal_sum (fun m : Fiber n h => term_smooth hn m.val) hr hw hb)

theorem kernel_smooth (hn : 0 < n) (p : Space n) (hp : 0 < p.1.re) :
    ContDiffAt ℂ ∞ (kernel hn) p := by
  unfold kernel
  simp only [div_eq_mul_inv]
  apply ContDiffAt.mul _ contDiffAt_const
  exact ContDiffAt.sum (fun h _ => part_smooth hn p hp h.val)

def field (hn : 0 < n) (t : ℝ) (M : Mat n) := kernel hn (t,M)

theorem field_smooth (hn : 0 < n) (ht : 0 < t) :
    ContDiff ℂ ∞ (field hn t) := by
  rw [contDiff_iff_contDiffAt]
  intro M
  exact (kernel_smooth hn ((t:ℂ),M) ht).comp M (contDiffAt_const.prodMk contDiffAt_id)

theorem field_value (hn : 0 < n) (ht : 0 < t) (g : SU n) :
    field hn t g.val = (density t g:ℂ) := by
  obtain ⟨v,hv⟩ := coordinates g.property
  rw [← density_spec hn ht g hv,field,kernel,Weyl.kernel]
  refine congrArg (fun z : ℂ => z / n.factorial) (sum_congr rfl fun h _ => ?_)
  refine tsum_congr fun m => ?_
  simp only [term,damp_real,chi_coordinates hn _ hv,Weyl.weight,summand]
  ring

end
end HeatKernel.FirstFoot.MatrixHeat
