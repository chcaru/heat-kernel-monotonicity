/-
Metric comparison on the entire orbit, including all cut pairs.
-/
import PolarHeat.GrassmannFrameOnto
import PolarHeat.OrientedOrbitDistance

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {D : CartanMatrix.System T G} {o : D.Orientation}

variable {M} [FiniteDimensional ℝ T] {X : Type} [MetricSpace X] [CompactSpace X]
    (q : M.Orbit X)

open ThreePlane
variable {s : ℕ} {e : T ≃ₗ[ℝ] Tangent s} (d : M.MatchedPeriods F (orientation e))
include d q

theorem MatchedPeriods.grassmann {r : ℝ} (hr : 0 < r)
    (hn : ∀ x, ∑ a, ∑ i, (e x a i)^2 = r * ‖x‖^2) :
    Describes r q.exp e := by
  refine ⟨hr,fun u => ?_,hn,d.frame_eq q,d.frames q,?_⟩
  · obtain ⟨v,hv,_⟩ := q.shortest u
    exact ⟨_,hv⟩
  have hl (x : T) : ThreePlane.length r (e x) = ‖x‖ := by
    rw [ThreePlane.length,hn,mul_div_cancel_left₀ _ hr.ne',Real.sqrt_sq (norm_nonneg _)]
  intro x y
  let L := ThreePlane.system e
  have hg (z : T) := same_frame e (mul_mem (L.shift_mem x) (L.shift_mem z)) (L.shift_mem y)
  obtain ⟨⟨a,ha,he⟩,hm⟩ := d.distance q x y
  refine ⟨⟨_,(hg a).mp ha,he.trans (hl a).symm⟩,?_⟩
  rintro l ⟨Z,hZ,rfl⟩
  obtain ⟨v,rfl⟩ := e.surjective Z
  exact hm ⟨v,(hg v).mpr hZ,hl v⟩

end SymmetricPair
end
end PolarHeat
