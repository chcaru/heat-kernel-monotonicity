/-
Transfer the terminal bound in the unit parameter to positive
arclength. A single generator, translated to each pole, a single
width and a single lower bound work across the whole family.
-/
import JointRays.Orders

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {ι : Type} {F : ι → SU n → ℝ} {w : ι → ℝ} {B : Fin d → Mat n}

def Together (h : Axes B) (F : ι → SU n → ℝ) (w : ι → ℝ) : Prop :=
  ∃ (X : Mat n) (hX : Turns.PathInGroup X), Geometric.Tangent X ∧ Turns.Minimizing X ∧
    0 < Turns.cost X ∧ ∃ b ∈ Set.Ioo (0:ℝ) (√(Turns.cost X)), ∃ c : ℝ, 0 < c ∧
      ∀ x : SU n,
        let γ := MatrixHeat.arc x X hX
        γ 0 = x ∧ h.Segment γ (√(Turns.cost X)) ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ √(Turns.cost X) → h.space.dist (γ r) (γ s) = s-r) ∧
        ∀ i,
          let f := fun s => F i (x⁻¹ * γ s)
          (∀ r ∈ Set.Icc b (√(Turns.cost X)), c * w i ≤ deriv f r) ∧
          StrictMonoOn f (Set.Icc b (√(Turns.cost X)))

variable {e : ℕ} {D : Fin e → Mat (d+2)} {G : ι → SU (d+2) → ℝ}

theorem simultaneous (h : Axes D) (hs : Terminal d G w) (hw : ∀ i, 0 < w i) :
    Together h G w := by
  obtain ⟨c,hc,hk⟩ := hs.rational hw
  obtain ⟨k,hy,hb,hh⟩ := hk.exists
  let y := projection d - CommonRay.spacing k
  let R := reach d y
  let b := 1 - CommonRay.spacing k^2
  obtain ⟨hR,hr⟩ := axis_segment h hy
  have hp : 0 < R := hR
  have hb' : b ∈ Set.Ioo (0:ℝ) 1 := hb
  let m := c * CommonRay.spacing k
  have hm : 0 < m := mul_pos hc (CommonRay.spacing_pos k)
  refine ⟨axis d y,(axis_tangent d y).path,axis_tangent d y,
    Turns.minimizing (minimal_edge d hy).1 (Turns.lift_width hy.1 hy.2),lift_cost d hy.2,
    b*R,⟨mul_pos hb'.1 hp,mul_lt_of_lt_one_left hp hb'.2⟩,m/R,div_pos hm hp,fun x =>
      ⟨(hr x).1,(hr x).2.1,(hr x).2.2,fun i => ?_⟩⟩
  let f := fun s => G i (onAxis d y s)
  have hv (r : ℝ) (ht : r ∈ Set.Icc (b*R) R) :
      m/R*w i ≤ deriv (fun s => f (s/R)) r := by
    have hu : m*w i ≤ deriv f (r/R) :=
      (hh i).1 (r/R) ⟨(le_div_iff₀ hp).mpr ht.1,(div_le_one hp).mpr ht.2⟩
    have hd := (differentiableAt_of_deriv_ne_zero
      ((mul_pos hm (hw i)).trans_le hu).ne').hasDerivAt.comp r ((hasDerivAt_id' _).div_const R)
    simp only [Function.comp_def] at hd
    rw [hd.deriv,show m/R*w i = m*w i*(1/R) by ring]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  simp only [MatrixHeat.arc,inv_mul_cancel_left]
  exact ⟨hv,mono (fun r h' => (mul_pos (div_pos hm hp) (hw i)).trans_le (hv r h'))⟩

end
end HeatKernel.FirstFoot.JointRays
