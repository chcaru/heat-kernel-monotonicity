/-
Combine polynomial bounds through any specified finite order using a common power of time.
-/
import PolarHeat.FastEvaluation

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set G}
    {n : ℕ}

lemma finite_powers {ι : Type} (s : Finset ι) (m : ι → ℕ) (C : ι → ℝ) (h : ∀ i, 0 < C i) :
    ∃ N : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ i ∈ s, C i / t^m i ≤ B / t^N := by
  have hp : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ => (h i).le
  refine ⟨∑ i ∈ s, m i,(∑ i ∈ s, C i)+1,by positivity,?_⟩
  intro t ht i hi
  exact div_le_div₀ (by positivity) ((Finset.single_le_sum (f:=C)
    (fun j _ => (h j).le) hi).trans (le_add_of_nonneg_right zero_le_one))
    (pow_pos ht.1 _) (pow_le_pow_of_le_one ht.1.le ht.2 (Finset.single_le_sum
      (f:=m) (fun _ _ => Nat.zero_le _) hi))

theorem Growth.finite (k : Growth U K) (ho : IsOpen U) (n : ℕ)
    (hc : IsCompact P) (hs : P ⊆ U) :
    ∃ N : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y, ∀ p ∈ P, ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (K t y) U p‖ ≤ B / t^N := by
  choose m C hC h using fun i => k.polynomial i P hc hs
  obtain ⟨N,B,hB,hb⟩ := finite_powers (Finset.range (n+1)) m C hC
  refine ⟨N,B,hB,?_⟩
  intro t ht y p hp i hi
  rw [iteratedFDerivWithin_of_isOpen _ ho (hs hp)]
  exact ((le_div_iff₀' (pow_pos ht.1 _)).mpr (h i t ht y p hp)).trans
    (hb t ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

end Stencil
end
end PolarHeat.Geometry
