/-
Semigroup in the quotient metric with the normalized Haar probability.
-/
import PolarHeat.FlatHomeo
import PolarHeat.WalkSemigroup

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section



open UnitAddTorus Module MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℝ V) {s t : ℝ}


def heat (t : ℝ) (x y : Flat (periods b)) : ℝ := scale b t * flatHeat (periods b) t x y

lemma pos (ht : 0 < t) (x y : Flat (periods b)) : 0 < heat b t x y :=
  mul_pos (scale_pos b ht) (theta_positive _ (by positivity : 0 < (4*t)⁻¹) _)

lemma via_coords (ht : 0 < t) (x y : Flat (periods b)) :
    ↑(heat b t x y) = profile b ht (coords b y - coords b x) := by
  rw [← coord_sub, ← (short_lift (y-x)).choose_spec.1,coord_proj,profile_apply]
  rfl

variable [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))]

omit [MeasurableSpace V] [BorelSpace V] in
lemma uniform : Walk.Uniform (law b) := by
  intro h _ x y
  rw [Walk.volumeAt,translate b x,Walk.volumeAt,translate b y]
  simp only [Walk.bump,dist_self_add_right]

variable [DecidableEq ι]

theorem kernel : Walk.Kernel (law b) (heat b) where
  pos _ := pos b
  joint t ht := by
    apply Complex.continuous_re.comp (f := (Complex.ofReal ∘ Function.uncurry (heat b t)))
    change Continuous fun x : Flat (periods b) × _ => (↑(heat b t x.1 x.2) : ℂ)
    simp only [via_coords b ht]
    fun_prop
  unit t ht x := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one,← integral_complex_ofReal,translate b x]
    simp only [via_coords b ht,← coord_sub,add_sub_cancel_left,Homeomorph.apply_symm_apply]
    exact profile_mass b ht
  law s hs t ht x y := by
    apply Complex.ofReal_injective
    rw [via_coords b (add_pos hs ht),← integral_complex_ofReal,translate b x,← semigroup b hs ht]
    apply integral_congr_ae
    filter_upwards with u
    rw [Complex.ofReal_mul,via_coords b hs,via_coords b ht,← coord_sub b (x + (coords b).symm u) x,
      add_sub_cancel_left,Homeomorph.apply_symm_apply,← coord_sub b y (x + (coords b).symm u),
      show y - (x + (coords b).symm u) = y - x - (coords b).symm u by abel,
      coord_sub,coord_sub,Homeomorph.apply_symm_apply]
end
end PolarHeat.FlatLaw
