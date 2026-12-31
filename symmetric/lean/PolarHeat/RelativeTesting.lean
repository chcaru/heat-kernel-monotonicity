/-
Positive functionals preserve two-sided errors relative to a nonnegative reference test plus the unit.
-/
import PolarHeat.UniformTesting

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable {J : Type*} {q : Filter J} {ε : J → ℝ} {u v : J → X} {p : J → C(X,ℝ)}

def Relative (p b : J → C(X,ℝ)) (q : Filter J) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in q, ∀ x, |p i x - b i x| ≤ δ * (b i x + 1)

theorem Relative.evaluate {b : J → C(X,ℝ)} (h : Relative p b q) (hl : Positive l)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in q, |l (p i) - l (b i)| ≤ δ * (l (b i)+l 1) := by
  filter_upwards [h δ hd] with i hi
  have h₁ := hl.mono (f:=p i-b i) (g:=δ • (b i+1)) fun x => (abs_le.mp (hi x)).2
  have h₂ := hl.mono (g:=p i-b i) (f:=-(δ • (b i+1))) fun x => (abs_le.mp (hi x)).1
  simpa only [map_neg,map_smul,smul_eq_mul,map_add,map_sub,abs_le] using And.intro h₂ h₁

end
end PolarHeat.Riemann.Diffusion
