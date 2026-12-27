/-
Countably many fixed segments with specified intervals suffice for all
times. No finite list of fixed pairs of distances suffices, even when
the points need not lie on a common geodesic.
-/
import CommonRay.Criterion

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MetricHeat
variable {d : ℕ} {B : Fin d → Mat n}

theorem countable (hn : 4 ≤ n) (h : Axes B) (a : SU n) :
    ∃ (γ : ℕ → ℝ → SU n) (R b : ℕ → ℝ),
      (∀ i, γ i 0 = a ∧ h.Segment (γ i) (R i) ∧ b i ∈ Set.Ioo (0:ℝ) (R i)) ∧
      ∀ t, 0 < t → ∃ i, ∀ s, t ≤ s →
        StrictMonoOn (fun r => heat s a (γ i r)) (Set.Icc (b i) (R i)) := by
  have hw (i : ℕ) : Shared h a (Set.Ici (1 / ((i:ℝ)+1))) := by
    apply (criterion hn h a (E := Set.Ici (1 / ((i:ℝ)+1))) Set.nonempty_Ici
      (fun _ ht => (show 0 < 1 / ((i:ℝ)+1) by positivity).trans_le ht)).mpr
    rw [csInf_Ici]
    positivity
  unfold Shared at hw
  choose γ R hh using hw
  choose b hb hm using fun i => (hh i).2.2
  refine ⟨γ,R,b,fun i => ⟨(hh i).1,(hh i).2.1,hb i⟩,fun t ht => ?_⟩
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt ht
  exact ⟨i,fun s hs => hm i s (hi.le.trans hs)⟩

theorem finite_pairs (hn : 0 < n) (h : Axes B) (a : SU n)
    {ι : Type} [Fintype ι] (x y : ι → SU n)
    (hd : ∀ i, h.space.dist a (x i) < h.space.dist a (y i)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, heat t a (y i) < heat t a (x i) := by
  simpa only [mem_univ,forall_const] using
    (univ : Finset ι).eventually_all.mpr (fun i _ => earlier hn h a _ _ (hd i))

end
end HeatKernel.FirstFoot.CommonRay
