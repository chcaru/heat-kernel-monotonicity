/-
Integrate the derivative bound along any increasing segment of the closed cell.
-/
import PolarHeat.SimplexCoordinates

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

namespace Ordered

lemma between {F : Set (Mirror V)} (hx : x ∈ region F) (hy : y ∈ region F)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : x+t • (y-x) ∈ region F := by
  intro w hw
  have ha := hx _ hw
  have hb := hy _ hw
  rw [Mirror.Holds] at ha hb ⊢
  rw [inner_add_right,real_inner_smul_right,inner_sub_right]
  nlinarith [ht.1,ht.2]

theorem compare_values {F : Set (Mirror V)} {g : V → ℝ}
    (hg : Differentiable ℝ g)
    (hd : ∀ z ∈ region F, ∀ p ∈ orthant f, fderiv ℝ g z p ≤ 0)
    (hs : space f = ⊤) (hx : x ∈ region F) (hy : y ∈ region F)
    (h : ∀ i, ⟪f i,x⟫ ≤ ⟪f i,y⟫) : g y ≤ g x := by
  have he : y-x ∈ orthant f :=
    ⟨by rw [hs]; trivial,fun i => by rw [inner_sub_right]; exact sub_nonneg.mpr (h _)⟩
  have hp (t : ℝ) : HasDerivAt (fun s : ℝ => g (x+s • (y-x)))
      (fderiv ℝ g (x+t • (y-x)) (y-x)) t := by
    have ht : HasDerivAt (fun s : ℝ => x+s • (y-x)) (y-x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    exact (hg _).hasFDerivAt.comp_hasDerivAt t ht
  have hl := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) 1)
    (fun t _ => (hp t).continuousAt.continuousWithinAt)
    (fun t _ => (hp t).hasDerivWithinAt)
    (fun t ht => hd _ (between hx hy (interior_subset ht)) _ he)
  simpa using hl (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

end Ordered

end
end PolarHeat.Harmonic
