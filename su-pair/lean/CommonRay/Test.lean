/-
The centered heat pairing differentiates to the pairing with the
Laplace–Beltrami operator, here on arbitrary intrinsic C² tests.
-/
import CommonRay.Fubini

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β t : ℝ} {f : SU n → ℝ}

theorem beltrami_cont (hn : 0 < n) (h : Axes B) (hf : h.Regular f) :
    Continuous (h.beltrami f) := by
  let b : Fin n := ⟨0,hn⟩
  have hh : h.beltrami f = MatrixHeat.rate (canonical_frame b) f :=
    funext (h.all_frames hn hf (canonical_frame b))
  rw [hh]
  exact regular_rate b ((h.regular_iff hn _).mp hf)

theorem beltrami_zero_mean (hn : 0 < n) (h : Axes B) (hf : h.Regular f) :
    (∫ x, h.beltrami f x ∂haar hn) = 0 := by
  have hr : MatrixHeat.Regular (fun _ : SU n => 1) :=
    ⟨fun _ => 1,contDiff_const,by simp⟩
  have hz (x : SU n) : MatrixHeat.rate h.toFrame (fun _ => 1) x = 0 := by
    simp [MatrixHeat.rate,Frame.operator,iteratedDeriv_succ,iteratedDeriv_zero]
  have he := regular_green hn h.toFrame ((h.regular_iff hn _).mp hf) hr
  simpa only [h.all_frames hn hf h.toFrame,hz,mul_one,mul_zero,integral_zero] using he

theorem pairing_sub (hn : 0 < n) (a : SU n) (hf : Continuous f) (ht : 0 < t) :
    pairing hn a f t = (∫ x, heat t a x * f x ∂haar hn) - ∫ x, f x ∂haar hn := by
  have hu := ((heat_from hn (canonical_frame ⟨0,hn⟩) a).regular _ ht).cont
  simp only [pairing,sub_mul,one_mul]
  exact integral_sub (haar_integrable hn (hu.mul hf)) (haar_integrable hn hf)

theorem pairing_deriv (hn : 0 < n) (h : Axes B) (a : SU n) (hf : h.Regular f) (ht : 0 < t) :
    HasDerivAt (pairing hn a f) (pairing hn a (h.beltrami f) t) t := by
  have hk := heat_from hn h.toFrame a
  have hr : MatrixHeat.Regular f := (h.regular_iff hn _).mp hf
  have hy : Set.Icc (t/2) (t+1) ×ˢ (Set.univ : Set (SU n)) ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    fun p hp => ⟨(half_pos ht).trans_le hp.1.1,trivial⟩
  have hd := haar_deriv hn (f := fun s x => heat s a x * f x)
    (g := fun s x => MatrixHeat.rate h.toFrame (heat s a) x * f x)
    (half_lt_self ht) (lt_add_one t)
    (fun s hs => (hk.regular _ ((half_pos ht).trans_le hs.1)).cont.mul hr.cont)
    ((hk.operator.mono hy).mul (hr.cont.comp continuous_snd).continuousOn)
    (fun s hs x => (hk.heat _ ((half_pos ht).trans_le hs.1) x).mul_const _)
  rw [pairing_sub hn a (beltrami_cont hn h hf) ht,beltrami_zero_mean hn h hf,sub_zero]
  simp_rw [h.all_frames hn hf h.toFrame]
  rw [← regular_green hn h.toFrame (hk.regular t ht) hr]
  apply (hd.sub_const (∫ x, f x ∂haar hn)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact pairing_sub hn a hr.cont hs

end
end HeatKernel.FirstFoot.CommonRay
