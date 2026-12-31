/-
A bounded lifting radius on any intrinsic universal cover of a compact geodesic base.
-/
import PolarHeat.BaseUniformRadius

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace LocalCover
variable [SimplyConnectedSpace A] [CompactSpace X] (c : LocalCover p)
    (j : PolarHeat.Joined A)
include c j

theorem base_cover (k : PolarHeat.Joined X) : Covering p := by
  haveI := joined_local j
  obtain ⟨r,hr,he⟩ := c.base_uniform j
  let U := fun a => p '' ball a (r/2)
  have ho : ∀ a, IsOpen (U a) := fun _ => c.2.1.isOpenMap _ isOpen_ball
  have hc : univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨a,rfl⟩ := c.1 x
    exact mem_iUnion.mpr ⟨a,a,mem_ball_self (half_pos hr),rfl⟩
  obtain ⟨s,hs,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨c.1,j,k,min r s,lt_min hr hs,fun a b hb => he a b (lt_min_iff.mp hb).1,?_⟩
  intro a x hx
  obtain ⟨i,hi⟩ := h (p a) (mem_univ _)
  obtain ⟨b,hb,hb'⟩ := hi (mem_ball_self hs)
  obtain ⟨y,hy,hy'⟩ := hi (mem_ball.mpr (show dist x (p a) < s by
    rw [dist_comm]; exact (lt_min_iff.mp hx).2))
  obtain ⟨g,ha,hg⟩ := c.homogeneous j b a hb'.symm
  have hd : dist b y < r := by
    rw [mem_ball] at hb hy
    linarith [dist_triangle_right b y i]
  refine ⟨g y,(hg _).trans hy',?_⟩
  rw [← ha,g.dist_eq,← he _ _ hd,hb',hy']
  exact hx

end LocalCover

end
end PolarHeat.Riemann
