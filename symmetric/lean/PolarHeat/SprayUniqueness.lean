/-
Local uniqueness and time change for solutions of the geodesic equation.
-/
import PolarHeat.SprayScaling
import Mathlib.Analysis.ODE.ExistUnique


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace GeodesicFamily

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

omit [FiniteDimensional ℝ E]

def solves (g : E → Form E) (f : ℝ → E × E) :=
  ∀ t ∈ I, HasDerivWithinAt f (spray g (f t)) I t

lemma solves.unique {f h : ℝ → E × E} {S : Set (E × E)} {K : NNReal}
    (hs : LipschitzOnWith K (spray g) S) (hf : solves g f) (hh : solves g h)
    (h₁ : Set.MapsTo f I S) (h₂ : Set.MapsTo h I S) (hz : f 0 = h 0) : Set.EqOn f h I :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => spray g) (s := fun _ => S)
    (fun _ _ => hs) (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht => h₁ (Set.Ico_subset_Icc_self ht))
    (fun t ht => (hh t ht).continuousWithinAt)
    (fun t ht => (hh t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht => h₂ (Set.Ico_subset_Icc_self ht)) hz

lemma unit_mul {t r : ℝ} (hr : r ∈ I) (ht : t ∈ I) : r*t ∈ I :=
  ⟨mul_nonneg hr.1 ht.1,(mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩

lemma solves.scale {f : ℝ → E × E} (hf : solves g f) {r : ℝ} (hr : r ∈ I) :
    solves g (fun t => slow r (f (r*t))) := by
  intro t ht
  have hm : Set.MapsTo (fun s => r*s) I I := fun _ hs => unit_mul hr hs
  have hd : HasDerivWithinAt (fun s => r*s) r I t := by
    simpa using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt (s := I)
  have he := (hf (r*t) (hm ht)).scomp t hd hm
  exact (scale_spray g (f (r*t)) r) ▸ (slow (E := E) r).hasFDerivAt.comp_hasDerivWithinAt t he
end GeodesicFamily
end
end PolarHeat.Geometry
