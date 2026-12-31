/-
A metric product splitting pulls back under similarity using the induced metrics on the two slices.
-/
import PolarHeat.ScaledComparison

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} {e : X ≃ₜ Y}

theorem split (h : Walk.Rescales e c) (b : Splits Y) : Splits X := by
  obtain ⟨A,B,d,f,ha,hb,q,g⟩ := b
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  let p := e.toEquiv.trans q
  let r (x : A) := p.symm (x,b₀)
  let s (y : B) := p.symm (a₀,y)
  have ri : Function.Injective r := fun _ _ t =>
    (Prod.mk.inj (p.symm.injective t)).1
  have si : Function.Injective s := fun _ _ t =>
    (Prod.mk.inj (p.symm.injective t)).2
  have k (x y : X) : (c * dist x y)^2 =
      dist (p x).1 (p y).1 ^ 2 + dist (p x).2 (p y).2 ^ 2 := by
    rw [← h.dist_eq]
    exact g (e x) (e y)
  refine Exists.intro A (Exists.intro B (Exists.intro (MetricSpace.induced r ri inferInstance)
    (Exists.intro (MetricSpace.induced s si inferInstance) (Exists.intro ha (Exists.intro hb
      (Exists.intro p ?_))))))
  intro x y
  change dist x y ^ 2 =
    dist (r (p x).1) (r (p y).1) ^ 2 + dist (s (p x).2) (s (p y).2) ^ 2
  apply mul_left_cancel₀ (pow_ne_zero 2 h.pos.ne')
  rw [mul_add,← mul_pow,← mul_pow,← mul_pow,k,k,k]
  simp [r,s]

end Homothety

end
end PolarHeat.Riemann
