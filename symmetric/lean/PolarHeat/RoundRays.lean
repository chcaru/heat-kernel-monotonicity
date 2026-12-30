/-
Each projected exponential ray is a geodesic on the whole real line, with the required speed.
-/
import PolarHeat.RoundExponential

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

variable [Nonempty (UnitVec F)]

lemma arc_germ (hr : 0 < r) (x : UnitVec E) (v : F) (t : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t),
    let a := s.sphereExp x (r⁻¹ • (z.1 • v))
    let b := s.sphereExp x (r⁻¹ • (z.2 • v))
    arc r a b = |z.1-z.2| * ‖v‖ ∧ arc r a b ^ 2 ≤ arc r a (opposite b) ^ 2 := by
  obtain ⟨u,hu⟩ := direction v
  let f := fun a : ℝ => a * (‖v‖ / r)
  have he (a : ℝ) : s.sphereExp x (r⁻¹ • (a • v)) = s.circle x u (f a) := by
    rw [← s.sphere_line,show f a = r⁻¹ * (a * ‖v‖) by unfold f;ring,
      mul_smul,mul_smul,hu]
  have hd : Continuous (fun p : ℝ × ℝ => |f p.1 - f p.2|) := by unfold f; fun_prop
  have ht : |f t - f t| < π/2 := by simp [pi_pos]
  filter_upwards [(hd.tendsto (t,t)).eventually (gt_mem_nhds ht)] with z hz
  change |f z.1 - f z.2| < π/2 at hz
  dsimp only
  rw [he,he,s.arc_circle _ _ (hz.le.trans (half_le_self pi_pos.le))]
  constructor
  · rw [show f z.1 - f z.2 = (z.1-z.2) * (‖v‖/r) by unfold f;ring,abs_mul,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hr.le)]
    field_simp
  have h₁ (a b : UnitVec E) : arc r a (opposite b) = r * π - arc r a b := by
    simp only [arc,opposite,inner_neg_right,arccos_neg,mul_sub]
  rw [h₁,s.arc_circle _ _ (hz.le.trans (half_le_self pi_pos.le))]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

lemma rays (h : Projection r ρ p) (a : Pair E) (v : Two F) :
    Geodesic ‖v‖ (fun t : ℝ => p (s.great r ρ a (t • v))) := by
  intro t
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((s.arc_germ h.pos a.1 v.fst t).and
    (s.arc_germ h.right a.2 v.snd t))
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  obtain ⟨⟨h₁,k₁⟩,⟨h₂,k₂⟩⟩ := hd
    (show (x,y) ∈ Metric.ball (t,t) δ by rw [Metric.mem_ball,Prod.dist_eq];exact max_lt hx hy)
  have hh : pairCost r ρ (s.great r ρ a (x • v)) (s.great r ρ a (y • v)) ≤
      pairCost r ρ (s.great r ρ a (x • v)) (anti (s.great r ρ a (y • v))) := add_le_add k₁ k₂
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [h.formula,min_eq_left hh,pairCost,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add]
  exact congrArg₂ (·+·) ((congrArg (· ^ 2) h₁).trans (mul_pow _ _ _))
    ((congrArg (· ^ 2) h₂).trans (mul_pow _ _ _))
end Frames
end
end PolarHeat.Round
