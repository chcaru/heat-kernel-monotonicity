/-
Duality of positive-time heat solutions via moving continuous tests at the initial time.
-/
import SpinCover.SpinSolutions

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

namespace Solution
variable {F H : Space n → ℝ}

def link (u v : ℝ → Space n) (t s : ℝ) := pairing (u s) (v (t-s))

theorem link_deriv (p : Solution a u) (q : Solution a v) (hs : s ∈ Set.Ioo 0 t) :
    HasDerivAt (link u v t) 0 s := by
  let d := fun r x => a.lap (u r) x * v (t-r) x - u r x * a.lap (v (t-r)) x
  have hj (r) (hr : r ∈ Set.Ioo 0 t) : 0 < t-r := sub_pos.mpr hr.2
  have he : (∫ x, d s x ∂haar n) = 0 := by
    unfold d
    rw [integral_sub (prod_int _ _) (prod_int _ _),← pairing_eq,← pairing_eq,
      a.green (p.regular s hs.1) (q.regular (t-s) (hj _ hs)),sub_self]
  rw [← he]
  refine haar_time (u := fun r x => u r x * v (t-r) x) (v := d) (Ioo_mem_nhds hs.1 hs.2)
    (fun r _ => (u r).continuous.mul (v (t-r)).continuous) ?_ ?_
  · intro r hr x
    let A := fun p : ℝ × GroupEl n => (t-p.1,p.2)
    have ha : Continuous A := (continuous_const.sub continuous_fst).prodMk continuous_snd
    have ho := (q.joint _ (hj _ hr) x).comp (x := (r,x)) ha.continuousAt
    have hp := (q.operator _ (hj _ hr) x).comp (x := (r,x)) ha.continuousAt
    exact ((p.operator r hr.1 x).mul ho).sub ((p.joint r hr.1 x).mul hp)
  intro r hr x
  have hd := (q.time _ (hj r hr) x).comp r ((hasDerivAt_id' r).const_sub t)
  apply ((p.time _ hr.1 x).mul hd).congr_deriv
  simp [d,sub_eq_add_neg]

theorem evaluate (p : Solution a u) (q : Solution a v) (h : Starts u F)
    (ht : 0 < t) (hs : s ∈ Set.Ioo 0 t) : link u v t s = F (v t) := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioo (0:ℝ) t := Ioo_mem_nhdsGT ht
  obtain ⟨w,hw,hp⟩ := exists_seq_forall_of_frequently he.frequently
  have hw' : Tendsto (fun j => t-w j) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=t)).sub (hw.mono_right nhdsWithin_le_nhds)
  have hl : Tendsto (fun j => link u v t (w j)) atTop (𝓝 (F (v t))) :=
    Polar.moving (E := Space n) (fun j => productForm (u (w j))) F
      (fun f => (h f).comp hw) ((q.cont ht).tendsto.comp hw')
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl
    (Eventually.of_forall fun j => ?_)
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (p.link_deriv q hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (p.link_deriv q hr).deriv) hs (hp j)

theorem dual (p : Solution a u) (q : Solution a v) (h : Starts u F) (k : Starts v H)
    (ht : 0 < t) : F (v t) = H (u t) := by
  have hs : t/2 ∈ Set.Ioo (0:ℝ) t := ⟨half_pos ht,half_lt_self ht⟩
  rw [← p.evaluate q h ht hs,← q.evaluate p k ht hs,link,link,sub_half,pair_symm]

end Solution
end
end HeatKernel.Spin
