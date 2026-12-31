/-
Rescale a solution of the geodesic spray to any subinterval.
-/
import PolarHeat.ScaledGeodesic

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace GeodesicFamily

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

variable {f : ℝ → E × E} {a b : ℝ}

omit [FiniteDimensional ℝ E]

def arc (a b : ℝ) (t : ℝ) := a + (b-a)*t

lemma in_arc (ha : a ∈ I) (hb : b ∈ I) : Set.MapsTo (arc a b) I I := by
  intro t ht
  rw [arc]
  constructor
  · nlinarith [ha.1,ht.2,mul_nonneg hb.1 ht.1]
  · nlinarith [ha.2,hb.2,ht.1,ht.2]

lemma solves.interval (hf : solves g f) (ha : a ∈ I) (hb : b ∈ I) :
    solves g (fun t => slow (b-a) (f (arc a b t))) := by
  intro t ht
  have hd : HasDerivWithinAt (arc a b) (b-a) I t := by
    unfold arc
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (b-a)).const_add a).hasDerivWithinAt (s:=I)
  have he := (hf _ (in_arc ha hb ht)).scomp t hd (in_arc ha hb)
  exact (scale_spray g _ _) ▸ (slow (E:=E) (b-a)).hasFDerivAt.comp_hasDerivWithinAt t he

end GeodesicFamily
end
end PolarHeat.Geometry
