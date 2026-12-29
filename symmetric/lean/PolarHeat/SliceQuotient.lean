/-
Construct slice spaces inside the original quotient. Identify their
metrics by minimizing only over periods supported on the slice.
-/
import PolarHeat.SymmetricCover

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type} [MetricSpace X] {U : Type} [MetricSpace U]
    {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {s t : Piece R L}

namespace Presentation
variable (p : Presentation X U R L Y) (d : Decomposition R L)


def factor (s : Piece R L) := Set.range (p.project ∘ p.place s)
def image (s : Piece R L) : Y s → p.factor s := Set.rangeFactorization _

lemma onto (s : Piece R L) : Function.Surjective (p.image s) :=
  Set.rangeFactorization_surjective

lemma dist_slice (s : Piece R L) (a b : Y s) :
    dist (p.image s a) (p.image s b) = dist (p.project (p.place s a)) (p.project (p.place s b)) :=
  rfl

lemma joint (a b : U) :
    IsLeast ((fun z => ∑ i,p.gap i (p.P.e a i) (p.P.e b i) z) '' (L : Set V))
      (dist (p.project a) (p.project b)^2) := by
  have h : ∀ c, p.project c = p.project b ↔
      c ∈ (fun z => p.shift z b) '' (L : Set V) := p.fiber b
  have hl := p.cover.least a b h
  convert! hl using 1
  apply Set.image_congr
  intro z hz
  rw [p.P.pythagoras]
  simp only [p.coordinate hz,gap]

include d

lemma cost_individual (s : Piece R L) (a b : Y s) (hz : z ∈ within L s.val) :
    dist (p.place s a) (p.shift z (p.place s b))^2 = p.gap s a b z := by
  rw [p.P.pythagoras,sum_eq_single s]
  · rw [p.coordinate hz.1,place,p.P.coordinate,p.P.coordinate,gap]
  · intro j _ he
    rw [p.coordinate hz.1,p.elsewhere d he.symm hz,place,
      p.P.unchanged _ _ he,p.P.unchanged _ _ he,dist_self]
    norm_num
  simp

lemma dist_quotient (s : Piece R L) (a b : Y s) :
    IsLeast (p.gap s a b '' (within L s.val : Set V))
      (dist (p.image s a) (p.image s b)^2) := by
  rw [p.dist_slice]
  obtain ⟨c,hc,hd⟩ := p.cover.lift (p.place s a) (p.project (p.place s b))
  obtain ⟨z,hz,rfl⟩ := (p.fiber _ _).mp hc
  have hh (w) (hw : w ∈ within L s.val) :
      dist (p.project (p.place s a)) (p.project (p.place s b))^2 ≤ p.gap s a b w := by
    rw [← p.cost_individual d _ _ _ hw]
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    simpa only [p.preserves hw.1] using p.cover.short (p.place s a) (p.shift w (p.place s b))
  refine ⟨?_,?_⟩
  · obtain ⟨w,hw,he⟩ := d.project hz s
    refine ⟨w,hw,le_antisymm ?_ (hh w hw)⟩
    have hu := p.P.projection_le (p.place s a) (p.shift z (p.place s b)) s
    rw [hd,p.coordinate hz,place,p.P.coordinate,p.P.coordinate,p.same s hz hw.1 he] at hu
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hu
  rintro _ ⟨w,hw,rfl⟩
  exact hh _ hw

end Presentation
end
end PolarHeat.Deck
