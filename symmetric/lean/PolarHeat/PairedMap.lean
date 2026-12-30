/-
Surjection from a pair of unit spheres onto a two-block metric factor.
-/
import PolarHeat.SphericalOrbit
import PolarHeat.BinaryOrbit

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Module Round Submodule
variable {A B : Submodule ℝ T} {r : ℝ} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nonempty (UnitVec A)] [Nonempty (UnitVec B)]
    (f : Round.Frames E A) (g : Round.Frames E B) (u : UnitVec E)

def paired (r : ℝ) (y : Pair E) : q.piece (A ⊔ B) :=
  q.coord (Submodule.add_mem _ (Submodule.mem_sup_left (f.longitude u r y.1).2)
    (Submodule.mem_sup_right (g.longitude u r y.2).2))

theorem paired_onto (s : M.Summand A) (ho : B ≤ Aᗮ)
    (a : M.Spherical A r) (b : M.Spherical B r)
    (ha : 2 ≤ finrank ℝ A) (hb : 2 ≤ finrank ℝ B) :
    Function.Surjective (q.paired f g u r) := by
  rintro ⟨z,v,hv,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,hc⟩ := a.onto f u ha hx
  obtain ⟨d,hd⟩ := b.onto g u hb hy
  have hc' : q.exp (f.longitude u r c) = q.exp x := q.inj (by rw [q.image,q.image,hc])
  have hd' : q.exp (g.longitude u r d) = q.exp y := q.inj (by rw [q.image,q.image,hd])
  refine ⟨(c,d),Subtype.ext ?_⟩
  change q.exp ((f.longitude u r c:T) + (g.longitude u r d:T)) = q.exp (x+y)
  rw [q.translated (s _ (f.longitude u r c).2 _ (ho (g.longitude u r d).2)),hd',
    ← q.translated (s _ (f.longitude u r c).2 _ (ho hy)),add_comm,add_comm x,
    q.translated (s _ (f.longitude u r c).2 _ (ho hy)).symm,
    q.translated (s _ hx _ (ho hy)).symm,hc']

end Orbit
end SymmetricPair
end
end PolarHeat
