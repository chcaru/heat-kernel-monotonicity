/-
Bounds for the Euler derivatives of the spatial factors in the SU(3) comparison.
-/
import ClassicalGroups.SeedEstimate

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem sin_bound (h : x ∈ Set.Icc 0 π) : x*cos x ≤ sin x := by
  let f := fun u : ℝ => sin u - u*cos u
  have hd (s : ℝ) : HasDerivAt f (s*sin s) s := by
    exact ((hasDerivAt_sin s).fun_sub ((hasDerivAt_id' s).fun_mul
      (hasDerivAt_cos s))).congr_deriv (by ring)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) π) hc.continuousOn
    (fun u _ => (hd u).hasDerivWithinAt)
    fun u hu => mul_nonneg (interior_subset hu).1
      (sin_nonneg_of_nonneg_of_le_pi (interior_subset hu).1 (interior_subset hu).2)
  have := hm (Set.left_mem_Icc.mpr pi_pos.le) h h.1
  simpa [f,sub_nonneg] using this

def Growth (f : ℝ → ℝ → ℝ) (x y m : ℝ) :=
  0 ≤ f x y ∧ ∃ a b, HasDerivAt (fun s => f s y) a x ∧ HasDerivAt (f x) b y ∧
    x*a + y*b ≤ m * f x y

variable {f q : ℝ → ℝ → ℝ} {m n : ℝ}

theorem Growth.mul (hf : Growth f x y m) (hg : Growth q x y n) :
    Growth (fun u v => f u v * q u v) x y (m+n) := by
  obtain ⟨hf0,a,b,hx,hy,ha⟩ := hf
  obtain ⟨hg0,c,d,hu,hv,hb⟩ := hg
  refine ⟨mul_nonneg hf0 hg0,_,_,hx.fun_mul hu,hy.fun_mul hv,?_⟩
  linear_combination q x y * ha + f x y * hb

theorem Growth.scale (hf : Growth f x y m) (ha : 0 ≤ a) :
    Growth (fun u v => a * f u v) x y m := by
  obtain ⟨hf0,c,d,hx,hy,h⟩ := hf
  refine ⟨mul_nonneg ha hf0,_,_,hx.const_mul a,hy.const_mul a,?_⟩
  linear_combination a * h

theorem Growth.sin (h : f x y ∈ Set.Icc 0 π) (hx : HasDerivAt (fun s => f s y) a x)
    (hy : HasDerivAt (f x) b y) (he : x*a + y*b = f x y) :
    Growth (fun u v => Real.sin (f u v)) x y 1 := by
  refine ⟨sin_nonneg_of_nonneg_of_le_pi h.1 h.2,_,_,hx.sin,hy.sin,?_⟩
  dsimp
  linear_combination sin_bound h + Real.cos (f x y) * he

theorem Growth.le (h : Growth f x y m) :
    x * deriv (fun u => f u y) x + y * deriv (f x) y ≤ m * f x y := by
  obtain ⟨_,a,b,hx,hy,he⟩ := h
  rwa [hx.deriv,hy.deriv]

theorem sin_x (hc : cell true x y) : Growth (fun u _ => sin u) x y 1 :=
  Growth.sin (f := fun u _ => u) ⟨cell_x hc,hc.2.2.1⟩
    (hasDerivAt_id' x) (hasDerivAt_const y x) (by ring)

theorem sin_y (hc : cell true x y) : Growth (fun _ v => sin v) x y 1 :=
  Growth.sin (f := fun _ v => v) ⟨hc.1,by linarith [cell_y hc,pi_pos]⟩
    (hasDerivAt_const x y) (hasDerivAt_id' y) (by ring)

theorem growth_three (hc : cell true x y) (t : ℝ) : Growth (three t) x y 3 := by
  have h : Growth (fun u v => sin (high u v)) x y 1 := by
    apply Growth.sin (f := high) _ (((hasDerivAt_id' x).add_const (3*y)).div_const 2)
      ((((hasDerivAt_id' y).const_mul 3).const_add x).div_const 2)
    · unfold high; ring
    · unfold high
      constructor <;> linarith [hc.1,hc.2.1,hc.2.2.1]
  have l : Growth (fun u v => sin (low u v)) x y 1 := by
    apply Growth.sin (f := low) _ (((hasDerivAt_id' x).sub_const (3*y)).div_const 2)
      ((((hasDerivAt_id' y).const_mul 3).const_sub x).div_const 2)
    · unfold low; ring
    · unfold low
      constructor <;> linarith [hc.1,hc.2.1,hc.2.2.1]
  rw [show (3:ℝ) = 1+1+1 by norm_num]
  exact (((sin_x hc).mul h).mul l).scale (exp_pos _).le

theorem growth_g (hc : cell true x y) : Growth g x y 1 := by
  have h : Growth (fun _ v => cos v) x y 0 := by
    refine ⟨by linarith [triangle_cos hc],_,_,hasDerivAt_const x _,hasDerivAt_cos y,?_⟩
    have hs := sin_nonneg_of_nonneg_of_le_pi hc.1 (show y ≤ π by linarith [cell_y hc,pi_pos])
    nlinarith [hc.1]
  rw [← add_zero (1:ℝ)]
  exact ((sin_x hc).scale (by norm_num : (0:ℝ) ≤ 2)).mul h

theorem growth_k (hc : cell true x y) : Growth k x y 1 := by
  have h : Growth (fun u v => cos u+2*cos v) x y 0 := by
    refine ⟨by linarith [neg_one_le_cos x,triangle_cos hc],_,_,
      (hasDerivAt_cos x).add_const _,((hasDerivAt_cos y).const_mul 2).const_add _,?_⟩
    have hs := sin_nonneg_of_nonneg_of_le_pi hc.1 (show y ≤ π by linarith [cell_y hc,pi_pos])
    have hx := sin_nonneg_of_nonneg_of_le_pi (cell_x hc) hc.2.2.1
    nlinarith [hc.1,cell_x hc]
  rw [← add_zero (1:ℝ)]
  exact ((sin_y hc).scale (by norm_num : (0:ℝ) ≤ 2)).mul h
end
end HeatKernel.FirstFoot.Triangle
