/-
The shortest rays to a product slice stay in that slice. Both projections admit short logarithms.
-/
import PolarHeat.MetricRectangle
import PolarHeat.OrbitRays

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ}

def horizontalLogs (p : Rectangle X A B) (d : q.Normal) : Set T :=
  {v | ‖v‖ < d.r ∧ (p.e (q.exp v)).2 = (p.e q.o).2}

def directions (p : Rectangle X A B) (d : q.Normal) : Submodule ℝ T :=
  Submodule.span ℝ (p.horizontalLogs d)

lemma scaled (hv : ‖v‖ < d.r) (ht : t ∈ Icc (0:ℝ) 1) :
    dist q.o (q.exp (t • v)) = t * ‖v‖ ∧
    dist (q.exp (t • v)) (q.exp v) = (1-t) * ‖v‖ := by
  have hm (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      dist q.o (q.exp (s • v)) = s * ‖v‖ := by
    have he : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul,Real.norm_of_nonneg hs.1]
    exact (d.near _ (he.trans_lt (lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg v) hs.2) hv))).1.trans he
  refine ⟨hm t ht,?_⟩
  have he := q.along v t 1
  rw [one_smul] at he
  exact he.trans (hm _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)

theorem on_axis (hv : v ∈ p.horizontalLogs d) (ht : t ∈ Icc (0:ℝ) 1) :
    (p.e (q.exp (t • v))).2 = (p.e q.o).2 := by
  obtain ⟨ha,hb⟩ := scaled d hv.1 ht
  exact p.between hv.2 (by rw [ha,hb,(d.near v hv.1).1]; ring)

theorem projected (hv : ‖v‖ < d.r) :
    ∃ w ∈ p.horizontalLogs d, (p.e (q.exp w)).1 = (p.e (q.exp v)).1 := by
  obtain ⟨w,he,hn⟩ := q.shortest (p.project q.o (q.exp v))
  have hu := p.shorter q.o (q.exp v)
  rw [(d.near v hv).1] at hu
  exact ⟨w,⟨hn.trans_lt (hu.trans_lt hv),by rw [he,p.coord]⟩,by rw [he,p.coord]⟩

end Rectangle
end
end PolarHeat
