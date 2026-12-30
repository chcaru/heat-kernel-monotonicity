/-
Add and multiply converging two-jets on a product neighborhood.
-/
import PolarHeat.SpatialJetLimits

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

variable {G F : ℝ → V → ℝ}  {n m : ℝ}
    {f g : V → ℝ}

namespace Spatial

namespace Limit
variable (a : Limit x G g) (b : Limit x F f)
include a b

lemma sub : Limit x (fun t => G t - F t) (g-f) := by
  refine ⟨(a.regular.and b.regular).mono fun _ h => h.1.sub h.2,
    a.smooth.sub b.smooth,a.value.sub b.value,?_,?_⟩
  · intro v
    rw [fderiv_sub (a.smooth.differentiableAt (by decide))
      (b.smooth.differentiableAt (by decide))]
    refine ((a.first v).sub (b.first v)).congr' ?_
    filter_upwards [a.regular,b.regular] with p ha hb
    rw [fderiv_sub (ha.differentiableAt (by decide)) (hb.differentiableAt (by decide))]
    rfl
  intro u v
  rw [second_sub a.smooth b.smooth]
  refine ((a.mixed u v).sub (b.mixed u v)).congr' ?_
  filter_upwards [a.regular,b.regular] with p ha hb using (second_sub ha hb u v).symm

lemma add : Limit x (fun t z => G t z + F t z) (fun z => g z + f z) := by
  simpa using! a.sub ((constant (x := x) (f := (0 : V → ℝ)) contDiffAt_const).sub b)

lemma mul : Limit x (fun t z => G t z * F t z) (fun z => g z * f z) := by
  refine ⟨(a.regular.and b.regular).mono fun _ h => h.1.mul h.2,
    a.smooth.mul b.smooth,a.value.mul b.value,?_,?_⟩
  · intro v
    rw [fixed_mul (a.smooth.differentiableAt (by decide)) (b.smooth.differentiableAt (by decide))]
    refine ((a.value.mul (b.first v)).add (b.value.mul (a.first v))).congr' ?_
    filter_upwards [a.regular,b.regular] with p ha hb using
      (fixed_mul (ha.differentiableAt (by decide)) (hb.differentiableAt (by decide)) v).symm
  intro u v
  rw [second_product a.smooth b.smooth]
  refine ((((a.value.mul (b.mixed u v)).add (b.value.mul (a.mixed u v))).add
    ((a.first u).mul (b.first v))).add ((b.first u).mul (a.first v))).congr' ?_
  filter_upwards [a.regular,b.regular] with p ha hb using (second_product ha hb u v).symm
end Limit

end Spatial
end
end PolarHeat.Riemann
