/-
Two locally distance-preserving maps from a geodesic space which agree
on a ball agree everywhere if the target has short unique continuation.
-/
import PolarHeat.LocalProjection
import PolarHeat.ExtendSegment

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {a b : A} {x y : X} {f : A → X} {r : ℝ}


def LocalMetric (f : A → X) (r : ℝ) := ∀ a b, dist a b < r → dist (f a) (f b) = dist a b

lemma LocalMetric.unique {g : A → X} (h : Joined A) (hp : 0 < r)
    (hu : ShortUnique X r) (hf : LocalMetric f r) (hg : LocalMetric g r)
    (a : A) (he : ∀ b, dist a b < r → f b = g b) : f = g := by
  funext b
  obtain ⟨γ,hγ,h₀,h₁⟩ := h a b
  let d := dist (γ 0) (γ 1)
  obtain ⟨u,hu',-,hs⟩ := scale_step hp d
  rw [← h₁]
  refine scaled_induction (P := fun t => f (γ t) = g (γ t)) hu' ?_ ?_ 1 (by simp)
  · intro t ht ht'
    apply he
    rw [← h₀,hγ _ (by simp) _ ht,zero_sub,abs_neg,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht' dist_nonneg).trans_lt hs
  intro t ht hl hc hb
  have ht₂ : t-2*u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have ht₁ : t-u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have h1 : dist (γ (t-2*u)) (γ (t-u)) = u*d := by
    rw [LocalFlats.advance hγ ht₂ ht₁ (by linarith),show t-u-(t-2*u) = u by ring]
  have h2 : dist (γ (t-u)) (γ t) = u*d := by
    rw [LocalFlats.advance hγ ht₁ ht (by linarith),sub_sub_cancel]
  have h3 : dist (γ (t-2*u)) (γ t) = 2*(u*d) := by
    rw [LocalFlats.advance hγ ht₂ ht (by linarith),sub_sub_cancel,mul_assoc]
  have hr : u*d < r := by linarith
  have hs' : 2*(u*d) < r := by linarith
  apply hu.opposite (f (γ (t-2*u))) (f (γ (t-u))) _ _ _ hs'
  · rw [hf _ _ (h1.trans_lt hr),h1]
  · rw [hf _ _ (h2.trans_lt hr),h2]
  · rw [hf _ _ (h3.trans_lt hs'),h3]
  · rw [hb,hg _ _ (h2.trans_lt hr),h2]
  rw [hc,hg _ _ (h3.trans_lt hs'),h3]

lemma ShortUnique.shrink {s : ℝ} (h : ShortUnique X r) (he : s ≤ r) : ShortUnique X s :=
  ⟨fun a b p q ht => h.between a b p q (ht.trans_le he),
    fun a b p q d ht => h.opposite a b p q d (ht.trans_le he)⟩
end
end PolarHeat
