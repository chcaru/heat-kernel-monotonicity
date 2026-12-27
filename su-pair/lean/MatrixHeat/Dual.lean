/-
Integrate a forward and a backward solution on the group. The
Green identity makes this pairing constant, without any invariance
or limiting condition on either solution.
-/
import MatrixHeat.Translation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {ι : Type} [Fintype ι] {B : ι → Mat n} {h : Frame B}
    {K H : ℝ → SU n → ℝ} {hn : 0 < n} {s : ℝ}

def dual (hn : 0 < n) (K H : ℝ → SU n → ℝ) (t s : ℝ) : ℝ :=
  ∫ g, K s g * H (t-s) g ∂haar hn

theorem dual_deriv (hn : 0 < n) (hk : Equation h K) (hh : Equation h H)
    (hs : s ∈ Set.Ioo 0 t) : HasDerivAt (dual hn K H t) 0 s := by
  obtain ⟨a,ha,ha'⟩ := exists_between hs.1
  obtain ⟨b,hb,hb'⟩ := exists_between hs.2
  have hi (r : ℝ) (hr : r ∈ Set.Icc a b) : 0 < r := ha.trans_le hr.1
  have hj (r : ℝ) (hr : r ∈ Set.Icc a b) : 0 < t-r := sub_pos.mpr (hr.2.trans_lt hb')
  let A := fun p : ℝ × SU n => (t-p.1,p.2)
  have hc : Continuous A := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hm : Set.MapsTo A (Set.Icc a b ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ) :=
    fun p hp => ⟨hj _ hp.1,trivial⟩
  have hy : Set.Icc a b ×ˢ (Set.univ : Set (SU n)) ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    fun p hp => ⟨hi _ hp.1,trivial⟩
  have ho := (hk.operator.mono hy).mul (hh.joint.comp hc.continuousOn hm)
  have hp := (hk.joint.mono hy).mul (hh.operator.comp hc.continuousOn hm)
  rw [← balance hn hk hh hs.1 (sub_pos.mpr hs.2)]
  refine haar_deriv hn (f := fun r x => K r x * H (t-r) x)
    (g := fun r x => rate h (K r) x * H (t-r) x - K r x * rate h (H (t-r)) x)
    ha' hb (fun r hr => (hk.regular r (hi r hr)).cont.mul (hh.regular _ (hj r hr)).cont)
    (ho.sub hp) ?_
  intro r hr x
  have hd := (hh.heat _ (hj r hr) x).comp r ((hasDerivAt_id' r).const_sub t)
  refine ((hk.heat _ (hi r hr) x).mul hd).congr_deriv ?_
  simp only [Function.comp_apply,mul_neg,mul_one,sub_eq_add_neg]

theorem dual_eq (hn : 0 < n) (hk : Equation h K) (hh : Equation h H)
    {r : ℝ} (hs : s ∈ Set.Ioo 0 t) (hr : r ∈ Set.Ioo 0 t) :
    dual hn K H t s = dual hn K H t r := by
  have hd (x) (hx : x ∈ Set.Ioo 0 t) := dual_deriv hn hk hh hx
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hs hr

end
end HeatKernel.FirstFoot.MatrixHeat
