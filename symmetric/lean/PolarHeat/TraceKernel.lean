/-
The average on a regular cover descends to a continuous kernel on the base.
-/
import PolarHeat.FiniteCover

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


namespace FiniteCover
variable (c : FiniteCover p U)

def trace (K : ℝ → A → A → ℝ) (t : ℝ) (x y : X) :=
  (Fintype.card ι : ℝ)⁻¹ *
    ∑ i,K t (Function.surjInv c.onto x) (U i (Function.surjInv c.onto y))

variable [CompactSpace A] (k : Canonical K) {t : ℝ}
include c k

lemma value (ht : 0 < t) (a b : A) :
    c.trace K t (p a) (p b) = (Fintype.card ι : ℝ)⁻¹ * ∑ i,K t a (U i b) := by
  let x := Function.surjInv c.onto (p a)
  let y := Function.surjInv c.onto (p b)
  obtain ⟨e,hx,he⟩ := c.transitive x a (Function.surjInv_eq _ _)
  rw [trace]
  congr 1
  refine Eq.trans ?_ (c.reindex y b e (fun i => by
    rw [he,c.preserve];exact Function.surjInv_eq _ _) (K t a))
  apply sum_congr rfl
  intro i _
  exact (k.invariant e t ht x (U i y)).symm.trans (by rw [hx])

lemma joint (ht : 0 < t) (h : Continuous (Function.uncurry (K t))) :
    Continuous (Function.uncurry (c.trace K t)) := by
  let f := Prod.map p p
  have hf : Continuous f := c.continuous.prodMap c.continuous
  have hs : Function.Surjective f := c.onto.prodMap c.onto
  rw [(hf.isClosedMap.isQuotientMap hf hs).continuous_iff]
  simp only [Function.comp_def,Function.uncurry,f,Prod.map,c.value k ht]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact h.comp (continuous_fst.prodMk ((U i).continuous.comp continuous_snd))

end FiniteCover
end
end PolarHeat
