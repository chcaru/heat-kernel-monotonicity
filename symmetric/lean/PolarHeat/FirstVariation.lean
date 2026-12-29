/-
A nonzero derivative of the lowest varying level implies the fixed-segment test.
-/
import PolarHeat.LayerEquation
import PolarHeat.FootRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {ι : Type} {D : Spectrum V ι} {r t : ℝ} {x u v : V}
    {L : Submodule ℤ V} {κ : Type} [Fintype κ] {R : κ → Factor V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)


lemma layer_symmetry {f : V → V} (h : ∀ t, 0 < t → ∀ x, D.profile t (f x) = D.profile t x)
    (r : ℝ) (x : V) : D.layer r (f x) = D.layer r x :=
  (D.extract (f x)).unique (D.extract x) (fun t ht => h t ht x) r

lemma layer_periodic (h : ∀ t, 0 < t → Periodic L (D.profile t)) (r : ℝ) :
    Periodic L (D.layer r) := fun x z hz =>
  D.layer_symmetry (f := (· - z)) (fun t ht y => h t ht y z hz) r x

def First (D : Spectrum V ι) (r : ℝ) : Prop :=
  ∀ b, b < r → ∀ x, D.layer b x = D.layer b 0

lemma slope_limit (h : D.First r) (x v : V) :
    Tendsto (fun t => exp (r*t) * fderiv ℝ (D.profile t) x v) atTop
      (𝓝 (fderiv ℝ (D.layer r) x v)) := by
  rw [D.layer_derivative,layer_mass]
  have he (b) (hb : b < r) : ((D.step (0,v)).series x).mass b = 0 := by
    rw [← layer_mass,← D.layer_derivative,show D.layer b = fun _ => D.layer b 0 from
      funext (h b hb),fderiv_const_apply]
    simp
  refine (((D.step (0,v)).series x).asymptotic he).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [D.slope ht,value _ ht]

theorem leading (h : D.First r) (hn : fderiv ℝ (D.layer r) x v ≠ 0) :
    Leading D.profile x v := by
  refine ⟨fun t => exp (r*t),fun s => fderiv ℝ (D.layer r) (x+s • v) v,
    Eventually.of_forall (fun _ => exp_pos _),?_,by simpa using hn,
    Eventually.of_forall (fun _ => D.slope_limit h _ _)⟩
  have hc := (D.layer_smooth r).continuous_fderiv (by simp)
  exact ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
    continuous_const).continuousAt

end Spectrum
end
end PolarHeat
