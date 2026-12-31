/-
Small solutions are the constructed shots with the same data and have constant kinetic energy.
-/
import PolarHeat.SpraySubinterval
import PolarHeat.ConstantSpeed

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

include H in
theorem capture :
    ∃ δ > (0:ℝ), ∀ f : ℝ → E × E, solves g f → Set.MapsTo f I (ball (x,0) δ) →
      ∀ t ∈ I, f t = U (f 0) (clamp t) ∧ energy g (f t) = energy g (f 0) := by
  have hg := H.regular.self_of_nhds 0
  rw [H.base] at hg
  obtain ⟨K,S,hS,hLip⟩ := ((spray_smooth (z:=(x,(0:E))) hg.1 hg.2).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp
    ((H.solves_near hr).and (H.speed.and (ball_mem_nhds (x,0) hr)))
  refine ⟨δ,hd,fun f hf hm t ht => ?_⟩
  obtain ⟨⟨hz,hf',hs⟩,hv,_⟩ := h (hm (show (0:ℝ) ∈ I by simp))
  have he := solves.unique hLip hf hf' (fun _ hu => hb (h (hm hu)).2.2)
    (fun _ hu => hb (hs hu)) hz.symm ht
  refine ⟨he,?_⟩
  rw [he,Function.comp_apply,hv]

end GeodesicFamily
end
end PolarHeat.Geometry
