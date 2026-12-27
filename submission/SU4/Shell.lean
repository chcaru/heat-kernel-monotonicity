/-
Finite sums grouped by width. There are at most (N+1)^2 labels
of width N, and the first three shells can be read off explicitly.
-/
import SU4.Index

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

def make (N : ℕ) (p : ℕ × ℕ) : Label := ⟨p.1,p.2,N-(p.1+p.2)⟩

def shell (N : ℕ) : Finset Label :=
  (((range (N+1)) ×ˢ (range (N+1))).filter (fun p => p.1+p.2 ≤ N)).image (make N)

theorem mem_shell (d : Label) (N : ℕ) : d ∈ shell N ↔ d.L = N := by
  rcases d with ⟨a,b,c⟩
  simp [shell, make, Label.L]
  omega

theorem card_shell (N : ℕ) : (shell N).card ≤ (N+1)^2 := by
  refine Finset.card_image_le.trans ((card_filter_le _ _).trans_eq ?_)
  rw [card_product,card_range,pow_two]

theorem grouped {f : Label → ℝ} {b : ℝ} (h : HasSum f b) :
    HasSum (fun N => ∑ d ∈ shell N, f d) b := by
  apply (h.tsum_fiberwise Label.L).congr_fun
  intro k
  have he : Label.L ⁻¹' ({k} : Set ℕ) = ↑(shell k) := by
    ext d
    exact (mem_shell d k).symm
  rw [he,tsum_fintype]
  exact (sum_attach _ (fun x => f x)).symm

theorem shell0 : shell 0 = {⟨0,0,0⟩} := by decide
theorem shell1 : shell 1 = {⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩} := by decide
theorem shell2 : shell 2 =
    {⟨2,0,0⟩,⟨1,1,0⟩,⟨1,0,1⟩,⟨0,2,0⟩,⟨0,1,1⟩,⟨0,0,2⟩} := by decide
theorem shell3 : shell 3 =
    {⟨3,0,0⟩,⟨2,1,0⟩,⟨2,0,1⟩,⟨1,2,0⟩,⟨1,1,1⟩,⟨1,0,2⟩,⟨0,3,0⟩,⟨0,2,1⟩,⟨0,1,2⟩,⟨0,0,3⟩} := by
  decide +kernel

lemma abc {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ (a+b+c)^3/27 := by
  have he : 0 ≤ (a+b-2*c)^2*(a+b+c/4) + 27*c*(a-b)^2/4 := by positivity
  linarith

theorem dim_bound (d : Label) : d.D ≤ ((d.L:ℝ)+3)^6 / 324 := by
  have h := abc (a := (d.a:ℝ)+1) (b := (d.b:ℝ)+1) (c := (d.c:ℝ)+1)
    (by positivity) (by positivity) (by positivity)
  have h₁ : (d.a:ℝ) + d.b + 2 ≤ d.a + d.b + d.c + 3 := by linarith
  have h₂ : (d.b:ℝ) + d.c + 2 ≤ d.a + d.b + d.c + 3 := by linarith
  unfold Label.D Label.L
  push_cast
  calc
    _ ≤ (((d.a:ℝ)+1+(d.b+1)+(d.c+1))^3/27)*(d.a+d.b+d.c+3)*
        (d.a+d.b+d.c+3)*(d.a+d.b+d.c+3)/12 := by gcongr
    _ = _ := by ring

end
end HeatKernel.FirstFoot.Witness
