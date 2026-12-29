/-
Neumann conditions at a nested family of faces from reflection symmetries.
-/
import PolarHeat.Truncation
import PolarHeat.SecondRules
import Mathlib.Analysis.InnerProductSpace.Dual

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable {n : ℕ} {f : Fin (n+1) → V} {x : V} {g : V → ℝ}

lemma Mirror.normal_deriv (w : Mirror V) (hg : DifferentiableAt ℝ g x)
    (hs : ∀ y, g (w.flip y) = g y) (hx : ⟪w.n,x⟫ = w.cut) :
    fderiv ℝ g x w.n = 0 := by
  by_cases hn : w.n = 0
  · rw [hn,map_zero]
  have he : w.linear w.n = - w.n := by
    rw [w.linear_eq,real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),two_smul,sub_add_cancel_left]
  have hl := fixed_line hg (w.linear w.n)
  have e (t : ℝ) : g (x + t • w.linear w.n) = g (x + t • w.n) := by
    rw [← hs (x + t • w.n)]
    have hfix := w.fixes x hx
    rw [Mirror.flip, map_add,map_smul]
    rw [Mirror.flip] at hfix
    congr 1
    rw [add_right_comm, hfix]
  simp only [e] at hl
  have hh := hl.unique (fixed_line hg w.n)
  rw [he,map_neg] at hh
  linarith

lemma panels_neumann (hg : DifferentiableAt ℝ g x)
    (hs : ∀ w ∈ panels f, ∀ y, g (w.flip y) = g y) (i : Fin (n+1))
    (hx : ∀ j, i ≤ j → ⟪f j,x⟫ = 0) : fderiv ℝ g x (f i) = 0 := by
  induction i using Fin.reverseInduction with
  | last =>
    have hw : Mirror.mk (f (Fin.last n)) 0 ∈ panels f := by simp [panels]
    exact Mirror.normal_deriv _ hg (hs _ hw) (by simp [hx _ le_rfl,Mirror.cut])
  | cast i ih =>
    have hw : Mirror.mk (f i.castSucc - f i.succ) 0 ∈ panels f :=
      Or.inr (Or.inr ⟨i,rfl⟩)
    have he := Mirror.normal_deriv _ hg (hs _ hw) (by
      simp [Mirror.cut,inner_sub_left,hx _ le_rfl,hx _ Fin.castSucc_lt_succ.le])
    change fderiv ℝ g x (f i.castSucc - f i.succ) = 0 at he
    rwa [map_sub,ih (fun j hj => hx j (Fin.castSucc_lt_succ.le.trans hj)), sub_zero] at he

lemma Frame.dual_nonpos [FiniteDimensional ℝ V] (hf : Frame f) {p : V} (hp : p ∈ orthant f)
    {l : V →L[ℝ] ℝ} (hl : ∀ i, l (f i) ≤ 0) : l p ≤ 0 := by
  let y := (InnerProductSpace.toDual ℝ V).symm l
  have he (v : V) : ⟪v,y⟫ = l v := (real_inner_comm ..).trans InnerProductSpace.toDual_symm_apply
  rw [← he,hf.form hp.1]
  simp_rw [he]
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (hp.2 i) (hf.pos i).le) (hl i)
end
end PolarHeat
