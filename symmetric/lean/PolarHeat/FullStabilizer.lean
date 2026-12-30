/-
The stabilizer of the tied representatives determines the shape of any invariant gradient.
-/
import PolarHeat.FullGradient

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

def reversal (f : Fin (n+1) → V) := Harmonic.reflect (f 0)

variable (h : Chart r f)
include h

lemma reversed (i) : reversal f (f i) = if i = 0 then -f i else f i := by
  by_cases e : i = 0
  · rw [e,if_pos rfl]
    exact mirror_neg (c := 1) one_ne_zero (by simp)
  rw [if_neg e]
  exact mirror_fixes (h.hf.ortho _ _ (Ne.symm e))

lemma reversed_center : reversal f (center f) = center f - f 0 := by
  have he (i) : reversal f (f i) = f i - if i = 0 then (2:ℝ) • f i else 0 := by
    rw [reversed h]
    split <;> simp [two_smul]
  rw [center,map_add,map_smul,map_smul,map_sum]
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  module

lemma swap_center (hi : i ≠ 0) (hj : j ≠ 0) : transposition r f i j (center f) = center f := by
  simp only [center,map_add,map_smul,map_sum,h.transposes,
    Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm,Equiv.sum_comp]

lemma stabilizer {G : V → ℝ} (hg : DifferentiableAt ℝ G (center f)) (hp : Periodic (half f) G)
    (hs : ∀ x, G (reversal f x) = G x)
    (ht : ∀ i j x, G (transposition r f i j x) = G x) :
    ∃ b, Gradient f (fderiv ℝ G (center f)) b := by
  refine ⟨fderiv ℝ G (center f) (f 1),?_,fun i hi => ?_⟩
  · have he : (fun u : ℝ => G (center f+u • f 0)) =
        (fun u : ℝ => G (center f+u • (-f 0))) := by
      ext1 u
      rw [← hs (center f+u • f 0),map_add,map_smul,reversed_center h,reversed h,
        if_pos rfl,sub_add_eq_add_sub,hp _ _ (cube_le _ (unit_mem f 0))]
    have hv := fixed_line hg (f 0)
    rw [he] at hv
    have hw := hv.unique (fixed_line hg (-f 0))
    rw [map_neg] at hw
    linarith
  have hj : (1 : Fin (n+1)) ≠ 0 := by
    intro e
    have ha := congrArg Fin.val e
    have hn : 1 ≤ n := by have := i.isLt;have := Fin.pos_of_ne_zero hi;omega
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at ha
    contradiction
  have he : (fun u : ℝ => G (center f+u • f i)) = fun u : ℝ => G (center f+u • f 1) := by
    ext1 u
    rw [← ht i 1 (center f+u • f i),map_add,map_smul,swap_center h hi hj,h.transposes,
      Equiv.swap_apply_left]
  have hv := fixed_line hg (f i)
  rw [he] at hv
  exact hv.unique (fixed_line hg (f 1))

end Full

end
end PolarHeat.ClassicalType
