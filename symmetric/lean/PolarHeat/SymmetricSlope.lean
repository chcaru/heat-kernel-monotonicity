/-
Centered derivatives, including at zeros of an absolute value.
-/
import PolarHeat.AverageSupport

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def centered (f : V → ℝ) (x v : V) (t : ℝ) :=
  (f (x+t • v) - f (x+(-t) • v)) / (2*t)

def Centered (f : V → ℝ) (x v : V) (d : ℝ) :=
  Tendsto (centered f x v) (𝓝[>] 0) (𝓝 d)

variable {f g : V → ℝ} {d b : ℝ}

lemma centered_of_deriv (h : HasDerivAt (fun t : ℝ => f (x+t • v)) d 0) :
    Centered f x v d := by
  have h₁ := h.tendsto_slope_zero_right
  have h₂ := h.tendsto_slope_zero_left.comp (show Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] 0) by
    simpa using (tendsto_neg_nhdsGT (a := (0:ℝ))))
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,Function.comp_def] at h₁ h₂
  have he := (h₁.add h₂).div_const 2
  rw [show (d+d)/2 = d by ring] at he
  refine he.congr' ?_
  exact Eventually.of_forall (fun t => by simp only [centered,inv_neg];ring)

lemma centered_abs_zero (h : HasDerivAt (fun t : ℝ => f (x+t • v)) d 0)
    (hz : f x = 0) : Centered (fun y => |f y|) x v 0 := by
  have h₁ := h.tendsto_slope_zero_right
  have h₂ := h.tendsto_slope_zero_left.comp (show Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] 0) by
    simpa using (tendsto_neg_nhdsGT (a := (0:ℝ))))
  simp only [zero_add,zero_smul,add_zero,hz,sub_zero,smul_eq_mul,Function.comp_def] at h₁ h₂
  have he := (h₁.abs.sub h₂.abs).div_const 2
  rw [sub_self,zero_div] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [centered,abs_mul,abs_inv,abs_neg,abs_of_pos (show 0 < t from ht)]
  ring

lemma Centered.mul (hf : Continuous f) (hg : Continuous g) (a : Centered f x v d)
    (c : Centered g x v b) : Centered (fun y => f y * g y) x v (d*g x + f x*b) := by
  have h₁ : Tendsto (fun t : ℝ => g (x+t • v)) (𝓝[>] 0) (𝓝 (g x)) := by
    have hh : Continuous (fun t : ℝ => g (x+t • v)) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have h₂ : Tendsto (fun t : ℝ => f (x+(-t) • v)) (𝓝[>] 0) (𝓝 (f x)) := by
    have hh : Continuous (fun t : ℝ => f (x+(-t) • v)) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  refine ((Tendsto.mul a h₁).add (h₂.mul c)).congr' ?_
  exact Eventually.of_forall fun t => by simp only [centered];ring
end
end PolarHeat.Harmonic
