/-
Take the nearest lifts in all coordinates independently in a finite metric product.
-/
import PolarHeat.EuclideanProduct

open Filter Set Metric Function Finset Real
open scoped Topology

namespace PolarHeat
noncomputable section

namespace MetricProduct
variable {ι : Type} [Fintype ι] {A B : ι → Type} [∀ i, MetricSpace (A i)]
    [∀ i, MetricSpace (B i)] {X : Type} [MetricSpace X]

variable (P : MetricProduct X B) {p : ∀ i, A i → B i}
    (c : ∀ i, Covering (p i))
include c

def down (P : MetricProduct X B) (p : ∀ i, A i → B i) (x : PiLp 2 A) : X :=
  P.e.symm (fun i => p i (x i))

omit c [∀ i, MetricSpace (A i)] in
@[simp] lemma e_down (p : ∀ i, A i → B i) (x : PiLp 2 A) (i : ι) :
    P.e (P.down p x) i = p i (x i) := congrFun (P.e.apply_symm_apply _) _

theorem onto : Surjective (P.down p) := by
  intro x
  choose a ha using fun i => (c i).onto (P.e x i)
  exact ⟨WithLp.toLp 2 a,P.e.injective (funext fun i => by rw [e_down];exact ha i)⟩

theorem lift_down (a : PiLp 2 A) (x : X) :
    ∃ b, P.down p b = x ∧ dist a b = dist (P.down p a) x := by
  choose b hb hd using fun i => (c i).lift (a i) (P.e x i)
  refine ⟨WithLp.toLp 2 b,P.e.injective (funext fun i => by rw [e_down];exact hb i),?_⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [square,P.pythagoras]
  exact sum_congr rfl fun i _ => by rw [e_down];exact congrArg (· ^ 2) (hd i)

end MetricProduct
end
end PolarHeat
