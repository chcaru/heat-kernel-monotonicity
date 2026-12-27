/-
Limits of the two transforms and of the derivative at a fixed angle.
-/
import FirstFoot.Transforms
import FirstFoot.InfiniteLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

namespace Converges

variable {f : ℕ → IntegerLaw} {p : IntegerLaw} (hp : Converges f p)

theorem test (w : ℤ → ℝ) (hw : ∀ i, |w i| ≤ 1) (h : Converges f p) :
    Tendsto (fun n => ∑' i, (f n).mass i * w i) atTop (𝓝 (∑' i, p.mass i*w i)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine tendsto_tsum_of_dominated_convergence (p.probability.summable.mul_left C)
    (fun i => (h.entries i).mul_const (w i)) (Eventually.of_forall fun n i => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((f n).positive _)]
  exact (mul_le_of_le_one_right ((f n).positive _) (hw i)).trans (hb n i)

include hp

theorem cosine (θ : ℝ) :
    Tendsto (fun n => (f n).evenPart θ) atTop (𝓝 (p.evenPart θ)) :=
  hp.test (fun i : ℤ => cos (i*θ)) fun _ => abs_cos_le_one _

theorem sine (θ : ℝ) :
    Tendsto (fun n => (f n).oddPart θ) atTop (𝓝 (p.oddPart θ)) :=
  hp.test (fun i : ℤ => sin (i*θ)) fun _ => abs_sin_le_one _

theorem labeled (θ : ℝ) :
    Tendsto (fun n => (f n).labelSine θ) atTop (𝓝 (p.labelSine θ)) := by
  obtain ⟨C,hC,hb⟩ := hp.bound
  refine tendsto_tsum_of_dominated_convergence (p.size_sum.summable.mul_left C)
    (fun i : ℤ => ((hp.entries i).const_mul (i:ℝ)).mul_const (Sine.wave i θ))
    (Eventually.of_forall fun n i => ?_)
  refine (Sine.majorant (f n).labelMass i θ).trans ?_
  rw [labelMass,abs_mul,abs_of_nonneg ((f n).positive _),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb n i) (abs_nonneg _)

theorem symmetric (hf : ∀ n, (f n).Symmetric) : p.Symmetric := by
  intro i
  exact tendsto_nhds_unique (hp.entries (-i)) ((hp.entries i).congr fun n => (hf n i).symm)

end Converges

theorem Symmetric.plus {p q : IntegerLaw} (hp : p.Symmetric) (hq : q.Symmetric) :
    (p.plus q).Symmetric := by
  intro i
  refine (p.plus_sum q (-i)).unique (((Equiv.neg ℤ).hasSum_iff.mpr (p.plus_sum q i)).congr_fun
    fun j => ?_)
  simp only [Function.comp_apply,Equiv.neg_apply,hp j,sub_neg_eq_add,
    show -i-j = -(i+j) by ring,hq (i+j)]

theorem Symmetric.point : IntegerLaw.point.Symmetric := by
  intro j
  simp [IntegerLaw.point]

theorem Symmetric.reflect (p : IntegerLaw) : (p.plus p.flip).Symmetric := by
  intro j
  rw [p.plus_comm p.flip (-j)]
  refine (p.flip.plus_sum p (-j)).unique
    (((Equiv.neg ℤ).hasSum_iff.mpr (p.plus_sum p.flip j)).congr_fun fun k => ?_)
  simp [flip,sub_eq_add_neg,add_comm]

end IntegerLaw

end
end HeatKernel.FirstFoot
