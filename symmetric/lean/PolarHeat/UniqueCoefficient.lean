/-
Recover the same smooth first transport coefficient from every overlapping local expansion.
-/
import PolarHeat.InteriorTail

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

def heatMass (R : ι → Factor V) (G : ℝ → V → ℝ) :=
  ((𝓝[>] (0:ℝ)).limUnder fun t => t ^ exponent R * G t 0)⁻¹

def firstAmplitude (R : ι → Factor V) (G : ℝ → V → ℝ) (x : V) :=
  (𝓝[>] (0:ℝ)).limUnder fun t =>
    (G t x * heatMass R G * reversePulse (exponent R) t x - amp R x) / t

def correction (R : ι → Factor V) (G : ℝ → V → ℝ) (x : V) :=
  firstAmplitude R G x / amp R x

namespace InteriorAt
variable (a : InteriorAt R x G)

lemma mass_eq : heatMass R G = a.package.mass := by
  rw [heatMass,a.package.diagonal.limUnder_eq,one_div,inv_inv]

lemma linear_germ : firstAmplitude R G =ᶠ[𝓝 x] a.poly.linear := by
  obtain ⟨pt,ht,px,hx,he⟩ := eventually_prod_iff.mp
    (a.tail_value.abs.eventually (ge_mem_nhds (lt_add_one _)))
  filter_upwards [hx,a.base,a.package.profile_eq] with y hy hb hp
  unfold firstAmplitude
  apply Tendsto.limUnder_eq
  have hu : Tendsto (fun t => t * a.remainder t y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).abs.mul_const (|a.poly.rest 0 x|+1)
    rw [abs_zero,zero_mul] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [ht] with t h
    rw [Function.comp_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (he h hy) (abs_nonneg _)
  have hl := hu.const_add (a.poly.linear y)
  rw [add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht : 0 < t := ht'
  rw [a.mass_eq,← hp _ ht,a.decompose ht,hb]
  field_simp
  ring

include a in
lemma smooth_correction : ContDiffAt ℝ ∞ (correction R G) x := by
  have hp : a.F 0 x ≠ 0 := by rw [a.base.self_of_nhds];exact (exp_pos _).ne'
  have he : correction R G =ᶠ[𝓝 x] fun y => a.poly.linear y / a.F 0 y := by
    filter_upwards [a.linear_germ,a.base] with y hy hz
    rw [correction,hy,hz]
  exact (a.poly.first.contDiffAt.div a.smooth_zero.contDiffAt hp).congr_of_eventuallyEq he
end InteriorAt
end
end PolarHeat.Riemann
