/-
Haar-preserving odd automorphisms and reflection symmetry of the fundamental solution.
-/
import SpinCover.SpinKernel

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem odd_twice (i : Fin n) (g : GroupEl n) : oddAction i (oddAction i g) = g := by
  apply blade_inj
  apply rep_injective
  rw [blade_odd,blade_odd,← mul_assoc,← mul_assoc,L_square,one_mul,mul_assoc,L_square,mul_one]

def oddHom (i : Fin n) : GroupEl n →* GroupEl n where
  toFun := oddAction i
  map_one' := odd_one i
  map_mul' g h := by
    apply blade_inj
    apply rep_injective
    rw [blade_odd,map_mul,map_mul,rep_mul,rep_mul,blade_odd,blade_odd,
      ← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ (L i) (L i),L_square,mul_one,
      mul_assoc (L i) _ (rep (blade h))]

theorem odd_measure (i : Fin n) : (haar n).map (oddAction i) = haar n := by
  let μ := (haar n).map (oddAction i)
  have hc : Continuous (oddAction i) := (reflection i).cont
  have hm : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hc.aemeasurable
  have hu : μ (⊤ : TopologicalSpace.PositiveCompacts (GroupEl n)) = 1 := measure_univ
  have hh : μ.IsHaarMeasure :=
    Measure.isHaarMeasure_map (haar n) (oddHom i) hc
      (Function.Involutive.surjective (odd_twice i)) (by simp)
  exact (Measure.haarMeasure_unique μ ⊤).trans (by rw [hu,one_smul];rfl)

theorem odd_dual (i : Fin n) (f h : Space n) :
    pairing ((reflection i).pull f) h = pairing f ((reflection i).pull h) := by
  have hc : Continuous (oddAction i) := (reflection i).cont
  let F (g : GroupEl n) := f g * h (oddAction i g)
  have hf : Continuous F := f.continuous.mul (h.continuous.comp hc)
  have he := integral_map (μ := haar n) hc.aemeasurable
    (hf.aestronglyMeasurable (μ := (haar n).map (oddAction i)))
  rw [odd_measure] at he
  simp only [F,odd_twice] at he
  exact he.symm

theorem Fundamental.reflected (p : Fundamental a u) (hn : 0 < n) (he : Even n)
    (i : Fin n) (ht : 0 < t) : (reflection i).pull (u t) = u t := by
  apply determine
  intro m f hf
  obtain ⟨v,q,rfl⟩ := flow_exists a hf
  rw [odd_dual,p.tests m _ (q.change hn he (reflection i)) t ht,p.tests m _ q t ht,
    Change.eval,show (reflection i).F 1 = 1 from odd_one _]
end
end HeatKernel.Spin
