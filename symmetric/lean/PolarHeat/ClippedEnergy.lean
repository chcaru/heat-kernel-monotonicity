/-
A square of the positive part is continuously differentiable even at zero. The energy speed is jointly continuous at every spatial point.
-/
import PolarHeat.ChamberEnergyTrace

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

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

def half_square (t : ℝ) := (max 0 t)^2 / 2

lemma square_line (t : ℝ) : HasDerivAt half_square (max 0 t) t := by
  have h (s : ℝ) (hs : s ≠ 0) : HasDerivAt half_square (max 0 s) s := by
    rcases hs.lt_or_gt with hs|hs
    · rw [max_eq_left hs.le]
      refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hs] with y hy
      simp [half_square,max_eq_left hy.le]
    rw [max_eq_right hs.le]
    have hd : HasDerivAt (fun y : ℝ => y^2 / 2) s s := by
      convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1
      all_goals first | rfl | norm_num
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with y hy using by rw [half_square,max_eq_right hy.le]
  by_cases he : t = 0
  · subst t
    exact hasDerivAt_of_hasDerivAt_of_ne (g := fun t => max 0 t) h
      (by unfold half_square;fun_prop) (by fun_prop)
  exact h t he

def density (c : Coordinates k V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ i, half_square (D (c.axis i) f x)

omit [FiniteDimensional ℝ V] in
lemma density_derivative (c : Coordinates k V) (h : ContDiff ℝ ∞ U) (t : ℝ) (x : V) :
    HasDerivAt (fun s => density c (slice U s) x) (speed c U t x) t := by
  unfold density speed
  apply HasDerivAt.fun_sum
  intro i _
  have hh := (square_line _).comp t (slice_time (smoothD h (spatial (c.axis i))) t x)
  simpa only [Function.comp_def,slice_grad h,plus] using! hh

end
end PolarHeat.Chamber
