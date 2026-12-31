/-
Covariant derivatives depend only on the metric germ and are homogeneous in the scalar field.
-/
import PolarHeat.HorizontalDerivative

open Filter
open scoped Topology

namespace PolarHeat.Geometry.Tensor
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g h : E → Form E} {f u : E → ℝ} {n : ℕ} {c : ℝ}

theorem covariant_germ (q : Args E n) (h₁ : g =ᶠ[𝓝 q.1] h)
    (h₂ : f =ᶠ[𝓝 q.1] c • u) :
    covariant g f n q = c * covariant h u n q := by
  induction n with
  | zero => exact h₂.eq_of_nhds
  | succ n ih =>
    have hh : horizontal g q = horizontal h q := by
      simp only [horizontal,symbols,h₁.eq_of_nhds,h₁.fderiv_eq]
    have hd : covariant g f n =ᶠ[𝓝 (tail q)] c • covariant h u n := by
      have ht : Tendsto Prod.fst (𝓝 (tail q)) (𝓝 q.1) := continuousAt_fst
      filter_upwards [ht.eventually h₁.eventually_nhds,ht.eventually h₂.eventually_nhds]
        with z hz hu using ih z hz hu
    change fderiv ℝ (covariant g f n) (tail q) (horizontal g q) =
      c * fderiv ℝ (covariant h u n) (tail q) (horizontal h q)
    rw [hh,hd.fderiv_eq,fderiv_const_smul_field]
    rfl

theorem covariant_zero (q : Args E n) (h₀ : f =ᶠ[𝓝 q.1] 0) :
    covariant g f n q = 0 := by
  simpa using covariant_germ (g := g) (h := g) (u := f) (c := 0) (f := f) q
    .rfl (by simpa using h₀)

end
end PolarHeat.Geometry.Tensor
