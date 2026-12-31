/-
The exponential of a horizontal vector remains in the horizontal slice for its full length.
-/
import PolarHeat.RectangleContinuation
import PolarHeat.TangentSplit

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
    {v w : T} {t : ℝ} [FiniteDimensional ℝ T]

theorem horizontal_exp (hv : v ∈ p.directions d) :
    (p.e (q.exp v)).2 = (p.e q.o).2 := by
  obtain ⟨h,hp,_,hh⟩ := scale_step d.pos ‖v‖
  have hm (t : ℝ) (ht : 0 ≤ t) (he : t ≤ 2*h) :
      ‖t • v‖ < d.r := by
    rw [norm_smul,Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_lt hh
  have hs (s t : ℝ) (hu : s ≤ t) (hw : t-s ≤ 2*h) :
      dist (q.exp (s • v)) (q.exp (t • v)) = (t-s) * ‖v‖ := by
    rw [q.along,(d.near _ (hm _ (sub_nonneg.mpr hu) hw)).1,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  rw [← one_smul ℝ v]
  refine scaled_induction (P := fun t => (p.e (q.exp (t • v))).2 = (p.e q.o).2)
    hp ?_ ?_ 1 (by simp)
  · intro t ht he
    apply (p.swap.short_normal d _ (hm t ht.1 he)).2
    rw [← p.complement,Submodule.orthogonal_orthogonal]
    exact (p.directions d).smul_mem _ hv
  intro t _ _ h₁ h₂
  refine (p.beyond (z:=q.exp (t • v)) (h₂.trans h₁.symm) ?_ ?_).trans h₁
  · rw [hs _ _ (by linarith) (by linarith),hs (t-h) t (by linarith) (by linarith)]
    ring
  rw [hs _ _ (by linarith) (by linarith),hs _ _ (by linarith) (by linarith)]
  ring
end Rectangle
end
end PolarHeat
