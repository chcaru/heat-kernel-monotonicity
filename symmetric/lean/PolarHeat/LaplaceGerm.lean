/-
Local value and C² germ of the Laplacian, with the linear operations needed for sheet averages.
-/
import PolarHeat.SmoothLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

namespace Fibre
variable {x : X} {f g : X → ℝ} {a b : ℝ}

def Jet (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (x : X) (f : X → ℝ) (a : ℝ) : Prop :=
  ContDiffAt ℝ 2 (inChart E f x) (chartAt E x x) ∧ laplacian E f x = a

lemma Jet.sub (hf : Jet E x f a) (hg : Jet E x g b) :
    Jet E x (fun y => f y - g y) (a-b) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  rw [←hf.2,←hg.2]
  simp only [laplacian,show inChart E (fun y => f y - g y) x =
      inChart E f x - inChart E g x from rfl,second_sub hf.1 hg.1,
    fderiv_sub (hf.1.differentiableAt (by decide)) (hg.1.differentiableAt (by decide)),
    sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

lemma Jet.add (hf : Jet E x f a) (hg : Jet E x g b) :
    Jet E x (fun y => f y + g y) (a+b) := by
  have hh : Jet E x (fun _ => 0) 0 := ⟨contDiffAt_const,laplacian_const 0 _⟩
  simpa using hf.sub (hh.sub hg)

lemma Jet.scale (hf : Jet E x f a) (r : ℝ) :
    Jet E x (fun y => r * f y) (r*a) := by
  refine ⟨contDiffAt_const.mul hf.1,?_⟩
  rw [←hf.2]
  simp only [laplacian,show inChart E (fun y => r * f y) x = r • inChart E f x from rfl,
    second_scalar hf.1,fderiv_const_smul (hf.1.differentiableAt (by decide)),
    smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end Fibre
end
end PolarHeat.Riemann
