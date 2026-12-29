/-
Product and power rules for symmetric derivatives with a logarithmic factor, including simple zeros.
-/
import PolarHeat.SymmetricSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable {f : V → ℝ} {a : ℝ}

lemma centered_abs (h : HasDerivAt (fun t : ℝ => f (x+t • v)) (f x * a) 0) :
    Centered (fun y => |f y|) x v (|f x| * a) := by
  rcases lt_trichotomy (f x) 0 with hn | hz | hp
  · rw [abs_of_neg hn,neg_mul]
    apply centered_of_deriv
    refine h.neg.congr_of_eventuallyEq ?_
    have he := h.continuousAt.eventually (gt_mem_nhds (show f (x + (0:ℝ) • v) < 0 by simpa using hn))
    exact he.mono fun _ hh => abs_of_neg hh
  · rw [hz,abs_zero,zero_mul]
    exact centered_abs_zero h hz
  rw [abs_of_pos hp]
  apply centered_of_deriv
  refine h.congr_of_eventuallyEq ?_
  have he := h.continuousAt.eventually (lt_mem_nhds (show 0 < f (x + (0:ℝ) • v) by simpa using hp))
  exact he.mono fun _ hh => abs_of_pos hh

lemma centered_pow (hf : Continuous f) (h : Centered f x v (f x * a)) (n : ℕ) :
    Centered (fun y => f y ^ n) x v (f x ^ n * ((n:ℝ)*a)) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,mul_zero]
    exact centered_of_deriv (hasDerivAt_const ..)
  | succ n ih =>
    simp only [pow_succ]
    convert! Centered.mul (hf.pow n) hf ih h using 1
    rw [Pi.pow_apply];push_cast;ring

omit [Fintype ι] in
lemma centered_prod {F : ι → V → ℝ} {A : ι → ℝ}
    (hf : ∀ i, Continuous (F i)) (h : ∀ i, Centered (F i) x v (F i x * A i)) (s : Finset ι) :
    Centered (fun y => ∏ i ∈ s, F i y) x v ((∏ i ∈ s, F i x) * ∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,mul_zero]
    exact centered_of_deriv (hasDerivAt_const ..)
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    convert! Centered.mul (hf i) (continuous_finsetProd _ (fun j _ => hf j)) (h i) ih using 1
    ring
end
end PolarHeat.Harmonic
