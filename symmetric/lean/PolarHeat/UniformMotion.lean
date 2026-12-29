/-
Differentiate translated or dilated smooth functions in the uniform norm on the compact patch.
-/
import PolarHeat.WeakControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section


open MeasureTheory

variable {X : Type} [TopologicalSpace X]



variable [CompactSpace X]

lemma derivative_family {f g : ℝ → C(X,ℝ)}
    (hg : ContinuousAt g 0) (h : ∀ u x, HasDerivAt (fun a => f a x) (g u x) u) :
    HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hg'⟩ := Metric.continuousAt_iff.mp hg ε he
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with u hu
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have hb (v : ℝ) (hv : v ∈ Set.uIcc 0 u) : ‖g v x-g 0 x‖ ≤ ε := by
    have hh : dist v 0 ≤ dist u 0 := by
      rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      rw [Set.mem_uIcc] at hv
      rcases hv with h₁|h₁ <;> rw [abs_le] <;>
        constructor <;> linarith [le_abs_self u,neg_le_abs u,h₁.1,h₁.2]
    have ht := hg' (hh.trans_lt hu)
    rw [dist_eq_norm] at ht
    exact ((g v-g 0).norm_coe_le_norm x).trans ht.le
  have hd (v : ℝ) : HasDerivAt (fun r => f r x-r*g 0 x) (g v x - g 0 x) v := by
    simpa using! (h v x).sub ((hasDerivAt_id' v).mul_const (g 0 x))
  have hm := (convex_uIcc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [sub_right_comm] using hm


open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : V → ℝ}

def displaced (f : V → ℝ) (hf : Continuous f) (y v : C(X,V)) (s : ℝ) : C(X,ℝ) :=
  ⟨fun x => f (y x + s • v x),by fun_prop⟩

lemma displace_deriv (E : Average X) (hf : ContDiff ℝ ∞ f) (y v : C(X,V))
    {D : C(X,ℝ)} (hd : ∀ x, D x = PDE.D (v x) f (y x)) :
    HasDerivAt (fun s => E.val (displaced f hf.continuous y v s)) (E.val D) 0 := by
  have hc := hf.continuous_fderiv (by simp)
  let g (s : ℝ) : C(X,ℝ) :=
    ⟨fun x => fderiv ℝ f (y x + s • v x) (v x),by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [g,ContinuousMap.coe_mk]
    fun_prop
  have he : D = g 0 := by ext x;simpa [g,PDE.D] using hd x
  rw [he]
  exact E.deriv (derivative_family hg.continuousAt fun u x => PDE.on_line hf (y x) (v x) u)
end
end PolarHeat.Face
