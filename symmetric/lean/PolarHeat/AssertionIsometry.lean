/-
Transfer the time quantifiers, the complete geodesic and the endpoint derivative by isometry.
-/
import PolarHeat.PaperQuantifiers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
  (e : X ≃ᵢ Y) {K : ℝ → X → X → ℝ}

def carry (K : ℝ → X → X → ℝ) (t : ℝ) (x y : Y) := K t (e.symm x) (e.symm y)

theorem carry_symm : carry e.symm (Riemann.carry e K) = K := by
  funext t x y
  simp only [Riemann.carry,e.symm_symm,e.symm_apply_apply]

theorem map_segment {γ : ℝ → X} (h : Segment γ) : Segment (e ∘ γ) := by
  simpa only [Segment,Function.comp_apply,e.dist_eq] using h

lemma Good.carry {t : ℝ} (h : Good K t) : Good (Riemann.carry e K) t :=
  ⟨h.1,fun γ hγ => h.2 (e.symm ∘ γ) (map_segment e.symm hγ)⟩

theorem good_carry {t : ℝ} : Good (Riemann.carry e K) t ↔ Good K t := by
  refine ⟨fun h => ?_,fun h => h.carry e⟩
  rw [← carry_symm (K := K) e]
  exact h.carry e.symm

lemma Strict.carry (h : Strict K) : Strict (Riemann.carry e K) := by
  intro t ht γ hγ hne
  exact h t ht _ (map_segment e.symm hγ) (by simpa only [Function.comp_apply,e.symm.dist_eq])

theorem Equivalent.carry {P : Prop} (h : Equivalent K P) : Equivalent (Riemann.carry e K) P := by
  have he : Strict (Riemann.carry e K) ↔ Strict K := by
    refine ⟨fun hs => ?_,fun hs => hs.carry e⟩
    rw [← carry_symm (K := K) e]
    exact hs.carry e.symm
  simpa only [Equivalent,ArbitrarilyLate,InfinitelyOften,good_carry,he] using h

theorem FixedRise.carry (h : FixedRise K) : FixedRise (Riemann.carry e K) := by
  obtain ⟨γ,hg,hs,hn,T,hT,ht⟩ := h
  refine ⟨e ∘ γ,?_,map_segment e hs,?_,T,hT,?_⟩
  · simpa only [Geodesic,Function.comp_apply,e.dist_eq] using hg
  · simpa only [Function.comp_apply,e.dist_eq] using hn
  simpa only [Riemann.carry,Function.comp_apply,e.symm_apply_apply] using ht

def Assertions (K : ℝ → X → X → ℝ) (P : Prop) : Prop :=
  Equivalent K P ∧ (¬P → {t | Good K t}.Finite ∧ FixedRise K)

theorem Assertions.carry {P : Prop} (h : Assertions K P) : Assertions (Riemann.carry e K) P :=
  ⟨h.1.carry e,fun hn => ⟨(h.1.carry e).finite hn,((h.2 hn).2).carry e⟩⟩

end
end PolarHeat.Riemann
