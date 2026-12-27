/-
A single smooth arc parametrized by intrinsic distance. Both endpoints
of the rising interval are included in the derivative estimate.
-/
import CommonRay.Matrix
import MetricHeat

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open MetricHeat Geometric
variable {a t c b : ℝ} {X : Mat n}

theorem rescale (a t : ℝ) (g : SU n) (hX : PathInGroup X)
    (hp : 0 < cost X) {r : ℝ} (hc : 0 < c)
    (hd : c * exp (-(t-a)*gap n) < deriv (fun s => density t (ray X hX s)) (r/√(cost X))) :
    c / √(cost X) * exp (-(t-a)*gap n) <
      deriv (fun s => heat t g (arc g X hX s)) r := by
  let R := √(cost X)
  have hR : 0 < R := sqrt_pos_of_pos hp
  have hh := (differentiableAt_of_deriv_ne_zero
    ((mul_pos hc (exp_pos _)).trans hd).ne').hasDerivAt.comp r ((hasDerivAt_id' r).div_const R)
  simp only [heat,arc,inv_mul_cancel_left]
  have he := hh.deriv
  simp only [Function.comp_def] at he
  rw [he]
  have heq : c / √(cost X) * exp (-(t-a)*gap n) =
      c * exp (-(t-a)*gap n) * (1 / √(cost X)) := by ring
  rw [heq]
  exact mul_lt_mul_of_pos_right hd (div_pos one_pos hR)

theorem mono {f : ℝ → ℝ} {r s : ℝ} (hf : ∀ x ∈ Set.Icc r s, 0 < deriv f x) :
    StrictMonoOn f (Set.Icc r s) :=
  strictMonoOn_of_deriv_pos (convex_Icc r s)
    (fun x hx => (differentiableAt_of_deriv_ne_zero (hf x hx).ne').continuousAt.continuousWithinAt)
    (fun x hx => hf x (interior_subset hx))

def Common (a : ℝ) {d : ℕ} {B : Fin d → Mat n} (h : Axes B) : Prop :=
  ∃ (X : Mat n) (hX : PathInGroup X), Tangent X ∧ Shortest X ∧ Minimizing X ∧
    0 < cost X ∧ ∃ b ∈ Set.Ioo (0:ℝ) (√(cost X)), ∃ c : ℝ, 0 < c ∧
      ∀ g : SU n,
        let γ := arc g X hX
        γ 0 = g ∧ h.Segment γ (√(cost X)) ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ √(cost X) → h.space.dist (γ r) (γ s) = s-r) ∧
        ∀ t, a ≤ t →
          let f := fun s => heat t g (γ s)
          (∀ r ∈ Set.Icc b (√(cost X)), c * exp (-(t-a)*gap n) < deriv f r) ∧
          StrictMonoOn f (Set.Icc b (√(cost X)))

theorem common (hn : 4 ≤ n) (ha : 0 < a) {d : ℕ} {B : Fin d → Mat n} (h : Axes B) :
    Common a h := by
  obtain ⟨X,hX,hT,hL,hm,hp,b,hb,c,hc,hr⟩ := matrix_bound hn ha
  let R := √(cost X)
  have hR : 0 < R := sqrt_pos_of_pos hp
  refine ⟨X,hX,hT,hL,hm,hp,b*R,⟨mul_pos hb.1 hR,mul_lt_of_lt_one_left hR hb.2⟩,
    c/R,div_pos hc hR,fun g => ⟨arc_start _ _,⟨h.smoothArc g hX,h.isometry g hX hT hm hp⟩,
    fun _ _ => h.distance g hX hT hm hp,?_⟩⟩
  intro t ht
  have hh (x : ℝ) (hx : x ∈ Set.Icc (b*R) R) : x/R ∈ Set.Icc b 1 :=
    ⟨(le_div_iff₀ hR).mpr hx.1,(div_le_one hR).mpr hx.2⟩
  have hs (x : ℝ) (hx : x ∈ Set.Icc (b*R) R) :=
    rescale a t g hX hp (r := x) hc (hr t ht _ (hh x hx))
  exact ⟨hs,mono (fun x hx => (mul_pos (div_pos hc hR) (exp_pos _)).trans (hs x hx))⟩

end
end HeatKernel.FirstFoot.CommonRay
