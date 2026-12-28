/-
The heat equation for one moving image, in reciprocal winding time.
-/
import ClassicalGroups.BridgeTrace

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}

variable {v : Fin n → ℤ} {i : Fin n}

abbrev Field (n : ℕ) := ℝ → Vec n → ℝ

def Solution (U : Field n) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x : Vec n, ∃ d : Vec n,
    (∀ i, ∃ g : ℝ → ℝ, (∀ y, HasDerivAt (fun z => U t (Function.update x i z)) (g y) y) ∧
      HasDerivAt g (d i) (x i)) ∧
    HasDerivAt (fun s => U s x) ((∑ i, d i)/4 + ((n:ℝ)^2/(2*t))*U t x) t

def image (a c : ℝ) (v : Fin n → ℤ) : Field n :=
  fun t x => det (table a c t v x)

theorem col (x : Vec n) (i : Fin n) (y : ℝ) :
    table a c t v (Function.update x i y) =
      Function.update (table a c t v x) i (fun j => f a c t (v i) (consecutive n j) y) := by
  ext l j
  by_cases h : l = i
  · subst l;rw [Function.update_self,table,Function.update_self]
  rw [Function.update_of_ne h,table,Function.update_of_ne h];rfl

theorem equation (a c : ℝ) (v : Fin n → ℤ) : Solution (image a c v) := by
  intro t ht x
  let A := table a c t v x
  refine ⟨fun i => det (Function.update A i (full a c t v x i)),?_,?_⟩
  · intro i
    let L := (form n).toContinuousLinearMap A i
    refine ⟨fun y => L (fun j => fx a c t (v i) (consecutive n j) y),fun y => ?_,?_⟩
    · simp only [image,col]
      have h : HasDerivAt (fun z j => f a c t (v i) (consecutive n j) z)
          (fun j => fx a c t (v i) (consecutive n j) y) y :=
        hasDerivAt_pi.mpr fun j => spatial a c t _ _ _
      exact L.hasFDerivAt.comp_hasDerivAt _ h
    have h : HasDerivAt (fun z j => fx a c t (v i) (consecutive n j) z)
          (full a c t v x i) (x i) := by
      apply hasDerivAt_pi.mpr
      intro j
      apply (reduction a c ht (v i) (consecutive n j) (x i)).congr_deriv
      simp only [full,Pi.add_apply,Pi.smul_apply,smul_eq_mul,td,residual,row]
      ring
    exact L.hasFDerivAt.comp_hasDerivAt _ h
  refine (differentiate (p := fun s => table a c s v x) (d := td a c t v x)
    (fun _ => hasDerivAt_pi.mpr fun _ => temporal a c ht _ _ _)).congr_deriv ?_
  change change A (td a c t v x) = change A (full a c t v x)/4 + _*det A
  unfold A
  rw [combined]
  ring

theorem Solution.sub {U V : Field n} (hu : Solution U) (hv : Solution V) :
    Solution (fun t x => U t x - V t x) := by
  intro t ht x
  obtain ⟨d,hd,he⟩ := hu t ht x
  obtain ⟨e,hf,hg⟩ := hv t ht x
  refine ⟨fun i => d i-e i,fun i => ?_,(he.fun_sub hg).congr_deriv ?_⟩
  · obtain ⟨f,h1,h2⟩ := hd i
    obtain ⟨g,h3,h4⟩ := hf i
    exact ⟨fun y => f y-g y,fun y => (h1 y).fun_sub (h3 y),h2.fun_sub h4⟩
  rw [sum_sub_distrib]; ring

theorem Solution.sum {ι : Type} (s : Finset ι) {U : ι → Field n} (hu : ∀ i, Solution (U i)) :
    Solution (fun t x => ∑ i ∈ s, U i t x) := by
  intro t ht x
  choose d hd he using fun i => hu i t ht x
  refine ⟨fun j => ∑ i ∈ s, d i j,fun j => ?_,
    (HasDerivAt.fun_sum (u := s) (fun i _ => he i)).congr_deriv ?_⟩
  · choose g h1 h2 using fun i => hd i j
    exact ⟨fun y => ∑ i ∈ s, g i y,fun y => HasDerivAt.fun_sum fun i _ => h1 i y,
      HasDerivAt.fun_sum fun i _ => h2 i⟩
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_comm]
end
end HeatKernel.FirstFoot.Bridge
