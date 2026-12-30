/-
Extend a prescribed orthonormal frame smoothly over a neighborhood by finite induction.
-/
import PolarHeat.UnitColumn
import PolarHeat.GeodesicFamily

open Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {ι : Type} [DecidableEq ι]

namespace MovingFrame

omit [FiniteDimensional ℝ E] in
theorem partial_frame {b : ι → E}
    (hb : ∀ i j, g x (b i) (b j) = if i = j then 1 else 0)
    (hg : ∀ᶠ y in 𝓝 x, Regular g y) (s : Finset ι) :
    ∃ v : ι → E → E, (∀ i, v i x = b i) ∧
      ∀ᶠ y in 𝓝 x, (∀ i ∈ s, ContDiffAt ℝ ∞ (v i) y) ∧
        ∀ i ∈ s, ∀ j ∈ s, g y (v i y) (v j y) = if i = j then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i _ => b i,fun _ => rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,hs⟩ := ih
    let u := fun y => subtract (g y) (fun j => v j y) s (b i)
    have hu : u x = b i := by simpa only [u,hv] using start i hi hb
    have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y := by
      filter_upwards [hs,hg] with y h hy
      exact regular (b i) h.1 hy.1
    obtain ⟨w,hw,hq⟩ := normalize_column hd (hg.mono fun _ h => h.1) (by rw [hu,hb,if_pos rfl])
    refine ⟨fun j => if j = i then w else v j,fun j => ?_,?_⟩
    · dsimp
      split
      · subst j;exact hw.trans hu
      exact hv j
    filter_upwards [hs,hg,hq] with y h hy hq'
    have hh (j : ι) (hj : j ∈ s) : j ≠ i := by rintro rfl;contradiction
    have ho (j : ι) (hj : j ∈ s) : g y (v j y) (w y) = 0 :=
      hq'.2.2 _ (orthogonal (v := fun j => v j y) (b i) h.2 hj)
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa only [if_true] using hq'.1
      simpa only [if_neg (hh j hj)] using h.1 j hj
    intro j hj' l hl'
    rcases Finset.mem_insert.mp hj' with rfl|hj <;> rcases Finset.mem_insert.mp hl' with rfl|hl
    · simp only [if_true,hq'.2.1]
    · simp only [if_true,if_neg (hh l hl),if_neg (hh l hl).symm]
      rw [hy.2.symm,ho _ hl]
    · simp only [if_true,if_neg (hh j hj),ho _ hj]
    simp only [if_neg (hh j hj),if_neg (hh l hl),h.2 j hj l hl]
end MovingFrame
end
end PolarHeat.Geometry
