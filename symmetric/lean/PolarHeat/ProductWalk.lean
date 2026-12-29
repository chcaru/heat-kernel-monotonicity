/-
Factorization of every finite Gaussian walk and therefore of the
intrinsic density on any product, including the empty product.
-/
import PolarHeat.ProductVolume

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {t h s : ℝ}

variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, CompactSpace (X i)]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)]


variable (P : MetricProduct Y X)

lemma tensor_step (t : ℝ) (f : ∀ i, X i → ℝ) (x : Y) :
    step (packed P μ) t (fun y => ∏ i, f i (P.e y i)) x =
      ∏ i, step (μ i) t (f i) (P.e x i) := by
  simp only [step,packed_density,← prod_mul_distrib]
  exact integral_tensor P (fun i y => density (μ i) t (P.e x i) y * f i y)

lemma tensor_iterates (t : ℝ) (f : ∀ i, X i → ℝ) (n : ℕ) :
    (step (packed P μ) t)^[n] (fun y => ∏ i, f i (P.e y i)) =
      fun x => ∏ i, (step (μ i) t)^[n] (f i) (P.e x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    exact funext (tensor_step P t (fun i => (step (μ i) t)^[n] (f i)))

lemma tensor_probe (t s : ℝ) (x y : Y) (n : ℕ) :
    probe (packed P μ) t s x y n = ∏ i, probe (μ i) t s (P.e x i) (P.e y i) n := by
  unfold probe walk
  rw [show density (packed P μ) s y = _ from funext (packed_density P s y)]
  exact congrFun (tensor_iterates P _ (fun i => density (μ i) s (P.e y i)) _) x

variable {K : ℝ → Y → Y → ℝ} {F : ∀ i, ℝ → X i → X i → ℝ}

def tensor (P : MetricProduct Y X) (F : ∀ i, ℝ → X i → X i → ℝ) (t : ℝ) (x y : Y) :=
  ∏ i, F i t (P.e x i) (P.e y i)

lemma tensor_limit (h : ∀ i, Limit (μ i) (F i)) :
    Limit (packed P μ) (tensor P F) := by
  intro t ht x y
  choose a ha hb using fun i => h i _ ht (P.e x i) (P.e y i)
  refine ⟨fun s => ∏ i, a i s,tendsto_finsetProd univ (fun i _ => ha i),?_⟩
  intro s hs
  refine (tendsto_finsetProd univ (fun i _ => hb i s hs)).congr' ?_
  exact Eventually.of_forall fun n => (tensor_probe P t s x y n).symm

theorem tensor_heat (h : ∀ i, Heat (F i)) : Heat (tensor P F) := by
  choose m hm ho hu hl using fun i => (h i).2
  exact ⟨fun t ht x y => prod_pos fun i _ => (h i).1 _ ht _ _,
    packed P m,inferInstance,inferInstance,packed_uniform P hu,tensor_limit P hl⟩

theorem factorization (k : Heat K) (h : ∀ i, Heat (F i)) (ht : 0 < t) :
    P.Factorization (K t) (fun i => F i t) :=
  ⟨fun i => (h i).1 _ ht,by rw [k.unique (tensor_heat P h) ht];intros;rfl⟩
end
end PolarHeat.Walk
