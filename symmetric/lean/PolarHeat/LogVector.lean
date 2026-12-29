/-
The normalized Jacobian transport equation at regular points. Keep the two logarithmic gradients separate until the mixed terms cancel.
-/
import PolarHeat.TripleCross
import PolarHeat.PolarEquation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


open Triple
open scoped ContDiff

def vector (R : ι → Factor V) (p : ℝ → ℝ) (x : V) :=
  ∑ i, ((R i).m / 2 * p ⟪(R i).a,x⟫) • (R i).a

def derivative (p : ℝ → ℝ) (C y : ℝ) := -p y ^ 2-C

def traceTerm (R : ι → Factor V) (p : ℝ → ℝ) (C : ℝ) (x : V) :=
  ∑ i, (R i).m / 2 * derivative p C ⟪(R i).a,x⟫ * ‖(R i).a‖^2

def diagonal (R : ι → Factor V) (p : ℝ → ℝ) (C : ℝ) (x v : V) :=
  ∑ i, (R i).m / 2 * derivative p C ⟪(R i).a,x⟫ * ⟪(R i).a,v⟫^2

def pot (R : ι → Factor V) (p : ℝ → ℝ) (C : ℝ) (x : V) :=
  traceTerm R p C x + ‖vector R p x‖^2

def Generic (R : ι → Factor V) (x : V) := ∀ i, active ⟪(R i).a,x⟫

lemma vector_test (R : ι → Factor V) (p : ℝ → ℝ) (x v : V) :
    ⟪vector R p x,v⟫ = ∑ i, (R i).m / 2 * p ⟪(R i).a,x⟫ * ⟪(R i).a,v⟫ := by
  simp only [vector,sum_inner,real_inner_smul_left]

lemma amp_vector (R : ι → Factor V) (x v : V) :
    ampSlope R x v = ⟪vector R rt x-vector R ct x,v⟫ := by
  rw [inner_sub_left,vector_test,vector_test,← sum_sub_distrib]
  simp only [ampSlope,fSlope,rt,ct,mul_sub,sub_mul]

lemma Generic.near (h : Generic R x) : ∀ᶠ z in 𝓝 x,Generic R z := by
  unfold Generic
  rw [eventually_all]
  exact fun i => (show Continuous (fun z => ⟪(R i).a,z⟫) by fun_prop).continuousAt.eventually
    (h i).near

lemma Generic.vector_deriv {p : ℝ → ℝ} {C : ℝ} (h : Generic R x) (hp : Law p C) (v : V) :
    HasDerivAt (fun t : ℝ => ⟪vector R p (x+t • v),v⟫) (diagonal R p C x v) 0 := by
  simp only [vector_test,diagonal]
  apply HasDerivAt.fun_sum
  intro i _
  simp only [inner_add_right,real_inner_smul_right]
  have he := ((hasDerivAt_id' (0:ℝ)).mul_const ⟪(R i).a,v⟫).const_add ⟪(R i).a,x⟫
  have hd := (((hp.deriv (h i)).comp_of_eq 0 he (by simp)).const_mul
    ((R i).m/2)).mul_const ⟪(R i).a,v⟫
  simp only [Function.comp_def] at hd
  apply hd.congr_deriv
  unfold derivative
  ring
end
end PolarHeat.ClassicalType
