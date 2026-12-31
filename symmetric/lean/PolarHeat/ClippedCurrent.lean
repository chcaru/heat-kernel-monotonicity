/-
The normal component of the full current vanishes on each panel, whether or not the density vanishes there.
-/
import PolarHeat.ClippedFrame
import PolarHeat.MirrorDerivatives
import PolarHeat.FluxSums

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

def total (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (f : V → ℝ) (x : V) :=
  ∑ i, current R n (D (c.axis i) f) x

lemma total_lip (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (hf : ContDiff ℝ ∞ f) :
    LocallyLipschitz (total c R n f) :=
  sum_lip fun i => current_lip R n (smoothD hf (c.axis i))

lemma total_inner (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ)
    (hf : ContDiff ℝ ∞ f) (x v : V) :
    ⟪v,total c R n f x⟫ = jac R n x * second f x v (clip c f x) := by
  have h (u : V) : fderiv ℝ (D u f) x v = second f x v u :=
    (fixed_line ((smoothD hf u).differentiable (by simp) x) v).unique
      (fixed_second (hf.of_le (by decide)) x v u)
  rw [real_inner_comm,total,sum_inner,clip,second,map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [current,real_inner_smul_left,gradV_inner,h,map_smul,smul_eq_mul,mul_assoc]
  rfl

theorem total_wall (R : κ → Factor V) (n : κ → ℕ) (hf : ContDiff ℝ ∞ f)
    (hw : w ∈ panels c.axes) (hm : ∀ y, f (w.flip y) = f y) (hx : ⟪w.n,x⟫ = w.cut) :
    ⟪w.n,total c R n f x⟫ = 0 := by
  have hz := mirror_zero (hf.differentiable (by simp)) hm hx
  rw [total_inner _ _ _ hf,mirror_second hf hm hx (clip_wall hw hz),mul_zero]

end
end PolarHeat.Chamber
