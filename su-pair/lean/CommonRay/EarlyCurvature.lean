/-
On a neighborhood of a nonidentity point the full family of axis
second derivatives decays exponentially at zero, uniformly in the
edge parameter. This follows just from values and the overlap bound.
-/
import CommonRay.FarCurvature

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {t a : ℝ}

def curvatureBound (C t : ℝ) (g : SU n) :=
  8 * C * (density (t/4) (1:SU n) / t) * √(density t g)

theorem early_curvature (hn : 0 < n) (g : SU n) (hg : g ≠ 1) (C : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun p : ℝ × SU n => curvatureBound C p.1 p.2 / damp b p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0) := by
  obtain ⟨a,ha,he⟩ := damped_heat hn g hg
  obtain ⟨A,hA⟩ := slow_diagonal hn
  refine ⟨a/2,half_pos ha,?_⟩
  let D := n^2-1
  have hl := ((((hA.comp half_time).comp (tendsto_fst (g := 𝓝 g))).const_mul
    (8*C*2^D))).mul (he ((D+1)*2)).sqrt
  rw [sqrt_zero,mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p ht
  have ht' : 0 < p.1 := ht
  have hz : 0 < p.1^(D+1) * damp (a/2) p.1 := mul_pos (pow_pos ht' _) (damp_pos _ _)
  have hv : p.1 ^ ((D+1)*2) * damp a p.1 = (p.1^(D+1) * damp (a/2) p.1)^2 := by
    rw [mul_pow,← damp_double,show 2*(a/2) = a by ring,pow_mul]
  rw [Function.comp_apply,Function.comp_apply,hv,sqrt_div (density_nonneg hn ht' _),
    sqrt_sq hz.le,curvatureBound,show p.1/2/2 = p.1/4 by ring]
  have hb := damp_pos (a/2) p.1
  change 8*C*2^D * ((p.1/2)^D * _) * _ = _
  rw [div_pow,pow_succ p.1 D]
  field_simp

theorem below_curvature (hn : 0 < n) (ht : 0 < t) {X : Mat n} (hX : Tangent X) {C : ℝ}
    (hC : cost X ≤ C) (g : SU n) :
    |bending hn X t g| ≤ curvatureBound C t g := by
  refine (curvature hn ht hX g).trans ?_
  have h : 0 ≤ density (t/4) (1:SU n) / t :=
    div_nonneg (density_nonneg hn (by positivity) _) ht.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 8)) h)
    (sqrt_nonneg (density t g))

theorem local_upper {F : ℝ → SU n → ℝ} {g : SU n} {b : ℝ} (hb : 0 < b)
    (hh : Tendsto (fun p : ℝ × SU n => F p.1 p.2 / damp b p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0)) :
    ∃ b : ℝ, 0 < b ∧ ∃ U ∈ 𝓝 g, ∃ a ∈ Set.Ioc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) a,
      ∀ x ∈ U, F t x ≤ damp b t := by
  obtain ⟨S,hS,U,hU,hu⟩ := mem_prod_iff.mp (hh.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨a,ha,has⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  refine ⟨b,hb,U,hU,min a 1,⟨lt_min ha zero_lt_one,min_le_right _ _⟩,?_⟩
  intro t ht x hx
  have he : F t x / damp b t < 1 :=
    hu (show (t,x) ∈ S ×ˢ U from ⟨has ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,hx⟩)
  rw [div_lt_iff₀ (damp_pos _ _),one_mul] at he
  exact he.le

theorem axis_early (d : ℕ) (g : SU (d+2)) (hg : g ≠ 1) :
    ∃ b : ℝ, 0 < b ∧ ∃ U ∈ 𝓝 g, ∃ a ∈ Set.Ioc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) a,
      ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ U, |bending (by omega) (axis d y) t x| ≤ damp b t := by
  obtain ⟨C,_,hC⟩ := axis_cost d
  have hp : 0 < d+2 := by omega
  obtain ⟨b',hb',he⟩ := early_curvature hp g hg C
  obtain ⟨b,hb,U,hU,a,ha,hh⟩ := local_upper (F := curvatureBound C) hb' he
  refine ⟨b,hb,U,hU,a,ha,fun t ht y hy x hx => ?_⟩
  exact (below_curvature hp ht.1 (axis_tangent d y) (hC y hy) x).trans (hh t ht x hx)

end
end HeatKernel.FirstFoot.CommonRay
