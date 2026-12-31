/-
Second jets of even functions on lines, including the sums used in the normal metric.
-/
import PolarHeat.NormalSinc

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

def Jet (f : ℝ → ℝ) (a : ℝ) :=
  Differentiable ℝ f ∧ HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) a 0

namespace Jet

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (c : ℝ) : Jet (fun _ => c) 0 := by
  refine ⟨differentiable_const _,hasDerivAt_const _ _,?_⟩
  simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem add (h : Jet f a) (k : Jet g b) : Jet (fun t => f t + g t) (a+b) := by
  have he : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t := by
    funext t
    exact ((h.1 t).hasDerivAt.fun_add (k.1 t).hasDerivAt).deriv
  refine ⟨h.1.add k.1,by simpa using h.2.1.fun_add k.2.1,?_⟩
  rw [he]
  exact h.2.2.fun_add k.2.2

theorem sum {ι : Type} (I : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i, Jet (f i) (a i)) :
    Jet (fun t => ∑ i ∈ I, f i t) (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Jet

end NormalCurvature
end
end PolarHeat
