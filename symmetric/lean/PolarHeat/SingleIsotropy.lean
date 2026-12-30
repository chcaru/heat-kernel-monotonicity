/-
Extend an isometry in a single transvection stabilizer, and keep continuity in the pointwise topology.
-/
import PolarHeat.IndependentTransvections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

variable (h : ∀ i, PointReflections (T i)) (x : PiLp 2 B) (i : ι)

variable [DecidableEq ι]

def extend (i : ι) (f : B i → B i) (y : PiLp 2 B) : PiLp 2 B :=
  WithLp.toLp 2 (Function.update y.ofLp i (f (y i)))

omit [Fintype ι] in
theorem cont_extend : Continuous (extend (B:=B) i) := by
  apply continuous_pi
  intro y
  exact (PiLp.continuous_toLp 2 B).comp ((continuous_update i).comp
    (continuous_const.prodMk (continuous_apply (y i))))

include h in
theorem lift_stabilizer {e : B i ≃ᵢ B i} (he : e ∈ transvections (T i))
    (hx : e (x i) = x i) :
    ∃ g ∈ transvections (product T), g x = x ∧ extend i e = (g : PiLp 2 B → PiLp 2 B) := by
  obtain ⟨g,hg,hi,hj⟩ := independent h x.ofLp i e he
  have eq : extend i e = (g : PiLp 2 B → PiLp 2 B) := by
    funext u
    ext j
    by_cases hn : j = i
    · subst j
      rw [hi]
      exact Function.update_self ..
    rw [hj j hn]
    exact Function.update_of_ne hn _ _
  refine ⟨g,hg,?_,eq⟩
  rw [← eq]
  simp only [extend,hx,Function.update_eq_self,WithLp.toLp_ofLp]

end PointReflections
end
end PolarHeat.Riemann
