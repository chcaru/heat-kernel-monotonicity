/-
One minimizing ray and a terminal closed interval for each nonzero
admissible positive measure. The witness is simultaneously valid
from every pole.
-/
import CommonRay.Arc
import CommonRay.Signs

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MetricHeat MeasureTheory
variable {ν : Measure ℝ} {d : ℕ} {B : Fin d → Mat n}

def Increases (h : Axes B) (f : SU n → ℝ) : Prop :=
  ∃ (X : Mat n) (hX : PathInGroup X), Tangent X ∧ Shortest X ∧ Minimizing X ∧
    0 < cost X ∧ ∃ b ∈ Set.Ioo (0:ℝ) (√(cost X)), ∀ g : SU n,
      let γ := arc g X hX
      let F := fun s => f (g⁻¹ * γ s)
      γ 0 = g ∧ h.Segment γ (√(cost X)) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ √(cost X) → h.space.dist (γ r) (γ s) = s-r) ∧
      (∀ r ∈ Set.Icc b (√(cost X)), 0 < deriv F r) ∧ StrictMonoOn F (Set.Icc b (√(cost X)))

theorem near_end {X : Mat n} (hX : Tangent X) (h1 : ray X hX.path 1 ≠ 1)
    (hn : 2 ≤ n) (hν : Admissible n ν)
    (hp : 0 < meanSpeed (by omega) ν X (ray X hX.path 1)) :
    ∃ b ∈ Set.Ioo (0:ℝ) 1, ∀ r ∈ Set.Icc b 1,
      0 < deriv (fun s => mixture ν (ray X hX.path s)) r := by
  have hc := (mean_cont hn hν hX h1).comp ((ray_cont hX.path).continuousAt (x := (1:ℝ)))
  have hh : ∀ᶠ x in 𝓝 (1:ℝ), 0 < deriv (fun s => mixture ν (ray X hX.path s)) x := by
    filter_upwards [hc.eventually (lt_mem_nhds hp),
      (ray_cont hX.path).continuousAt.eventually_ne h1] with x hx he
    have hd := mixture_deriv hn hν hX 1 (r := x) (by rw [one_mul]; exact he)
    simp only [one_mul] at hd
    rw [hd.deriv]
    exact hx
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hl zero_lt_one)
  obtain ⟨hlb,hpb⟩ := max_lt_iff.mp hb
  exact ⟨b,⟨hpb,hb'⟩,fun _ hr => hs ⟨hlb.trans_le hr.1,hr.2.trans_lt hu⟩⟩

theorem increasing_arc (h : Axes B) {X : Mat n} (hT : Tangent X)
    (hL : Shortest X) (hm : Minimizing X) (hp : 0 < cost X)
    {f : SU n → ℝ} {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hd : ∀ r ∈ Set.Icc b 1, 0 < deriv (fun s => f (ray X hT.path s)) r) :
    Increases h f := by
  let R := √(cost X)
  have hR : 0 < R := sqrt_pos_of_pos hp
  refine ⟨X,hT.path,hT,hL,hm,hp,b*R,⟨mul_pos hb.1 hR,mul_lt_of_lt_one_left hR hb.2⟩,
    fun g => ⟨arc_start _ _,⟨h.smoothArc g _,h.isometry g _ hT hm hp⟩,
      fun _ _ => h.distance g _ hT hm hp,?_⟩⟩
  simp only [arc,inv_mul_cancel_left]
  suffices hf : ∀ r ∈ Set.Icc (b*R) R,
      0 < deriv (fun s => f (ray X hT.path (s/R))) r from ⟨hf,mono hf⟩
  intro r hr
  have hv := hd (r/R) ⟨(le_div_iff₀ hR).mpr hr.1,(div_le_one hR).mpr hr.2⟩
  have hh := (differentiableAt_of_deriv_ne_zero hv.ne').hasDerivAt.comp r
    ((hasDerivAt_id' r).div_const R)
  simp only [Function.comp_def] at hh
  rw [hh.deriv]
  exact mul_pos hv (div_pos one_pos hR)

theorem positive_edge {m : ℕ} {C : Fin d → Mat (m+2)} (hm : 2 ≤ m) (h : Axes C)
    (hν : Admissible (m+2) ν) : Increases h (mixture ν) := by
  obtain ⟨y,hy,hp⟩ := mean_endpoint hm hν
  have hl := minimal_edge m hy
  obtain ⟨b,hb,hd⟩ := near_end (axis_tangent m y) (endpoint_ne m hy) (by omega) hν hp
  exact increasing_arc h (axis_tangent m y) (log_bound hl)
    (minimizing hl.1 (lift_width hy.1 hy.2)) (lift_cost m hy.2) hb hd

theorem positive (hn : 4 ≤ n) (h : Axes B) (hν : Admissible n ν) :
    Increases h (mixture ν) := by
  generalize he : n = k at *
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  exact positive_edge (by omega) h hν

end
end HeatKernel.FirstFoot.CommonRay
