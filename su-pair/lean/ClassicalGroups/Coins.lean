/-
A countable independent Bernoulli family, with the two signs realized on disjoint coordinates.
-/
import ClassicalGroups.IntegerProbability

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open IntegerLaw RayCount MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {T t : ℝ}

abbrev Index := ℕ × Bool
abbrev Space := Index → ℤ

def bitAt (i : Index) (sample : Space) := sample i

theorem bit_measurable (i : Index) : Measurable (bitAt i) := measurable_pi_apply i

def pairAt (k : ℕ) (sample : Space) := bitAt (k,true) sample - bitAt (k,false) sample

def subtotal (N : ℕ) (sample : Space) := ∑ i ∈ range N, pairAt i sample

theorem pair_measurable (i : ℕ) : Measurable (pairAt i) :=
  (bit_measurable _).sub (bit_measurable _)

theorem subtotal_measurable (N : ℕ) : Measurable (subtotal N) := by
  unfold subtotal
  exact Finset.measurable_sum _ fun i _ => pair_measurable i

theorem separated {μ : Measure Space} (hi : iIndepFun bitAt μ) (k : ℕ) :
    IndepFun (subtotal k) (pairAt k) μ := by
  let S : Finset Index := range k ×ˢ univ
  let Q : Finset Index := {k} ×ˢ univ
  have h : Disjoint S Q := by
    simp [S,Q,Finset.disjoint_left]
    exact fun _ h' => h'.ne
  let i (j : Fin k) (b : Bool) : S := ⟨(j.val,b),by simp [S]⟩
  let l (b : Bool) : Q := ⟨(k,b),by simp [Q]⟩
  let f (x : S → ℤ) := ∑ j : Fin k, (x (i j true) - x (i j false))
  let g (x : Q → ℤ) := x (l true) - x (l false)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have he : f ∘ (fun sample (j : S) => bitAt j.val sample) = subtotal k := by
    ext sample
    exact Fin.sum_univ_eq_sum_range (fun j => pairAt j sample) k
  have ha := (hi.indepFun_finset S Q h bit_measurable).comp hf hg
  rw [he] at ha
  exact ha

namespace Row

variable (R : Row n T)

def coin (j : ℕ) := bern (R.alpha_range j).1

def μ : Measure Space := Measure.infinitePi fun i : Index => (pmf (R.coin i.1)).toMeasure

instance probability : IsProbabilityMeasure R.μ := by
  unfold μ
  infer_instance

theorem independent : iIndepFun bitAt R.μ :=
  iIndepFun_infinitePi (P := fun i : Index => (pmf (R.coin i.1)).toMeasure)
    (X := fun _ => id) (fun _ => measurable_id)

theorem bit_law (i : Index) : Realizes R.μ (bitAt i) (R.coin i.1) := by
  intro k
  rw [measureReal_def,← Measure.map_apply (bit_measurable i) (measurableSet_singleton _)]
  unfold μ bitAt
  rw [Measure.infinitePi_map_eval]
  exact pmf_real _ _

theorem pair_law (i : ℕ) : Realizes R.μ (pairAt i) (RayCount.pair R.labels 0 i) := by
  rw [R.pair_id]
  have h := R.independent.indepFun (show (i,true) ≠ (i,false) by simp)
  have hi : IndepFun (bitAt (i,true)) (fun sample => -bitAt (i,false) sample) R.μ :=
    h.comp measurable_id measurable_neg
  unfold pairAt
  simp only [sub_eq_add_neg]
  exact (R.bit_law (i,true)).add (R.bit_law (i,false)).neg
    (bit_measurable _) (bit_measurable _).neg hi

theorem subtotal_law (N : ℕ) : Realizes R.μ (subtotal N) (RayCount.trunc R.labels 0 N) := by
  induction N with
  | zero =>
    rw [show subtotal 0 = fun _ => 0 by ext; simp [subtotal]]
    exact realizes_zero R.μ
  | succ N ih =>
    have h : subtotal (N+1) = fun sample => subtotal N sample + pairAt N sample := by
      ext
      rw [subtotal,sum_range_succ]
      rfl
    rw [h]
    exact ih.add (R.pair_law N) (subtotal_measurable _) (pair_measurable _)
      (separated R.independent N)

end Row
end
end HeatKernel.FirstFoot.Winding
