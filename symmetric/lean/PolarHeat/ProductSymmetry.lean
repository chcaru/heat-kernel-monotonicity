/-
The point symmetry on a metric product is forced to agree with the
coordinate symmetries. No action on a component is assumed.
-/
import PolarHeat.SymmetryLift
import PolarHeat.OneFactor

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    {A X : Type*} [MetricSpace A] [MetricSpace X]


namespace MetricProduct

variable (P : MetricProduct A Y) (B : ∀ i, Symmetries (Y i))

lemma projection_le (a b : A) (i : ι) : dist (P.e a i) (P.e b i) ≤ dist a b := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [P.pythagoras]
  exact single_le_sum (f := fun j => dist (P.e a j) (P.e b j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

def mirror (a b : A) := P.e.symm fun i => (B i).flip (P.e a i) (P.e b i)

lemma mirror_dist (a b c : A) :
    dist (P.mirror B a b) (P.mirror B a c) = dist b c := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [P.pythagoras,P.pythagoras]
  simp [mirror,fun i => ((B i).isometry _).dist_eq]

lemma mirror_local (a b : A) (hd : ∀ i, dist a b < (B i).r) :
    dist b (P.mirror B a b) = 2 * dist a b := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg two_pos.le dist_nonneg)).mp
  rw [P.pythagoras,mul_pow,P.pythagoras,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mirror,Equiv.apply_symm_apply,(B i).opposite _ _
    ((P.projection_le a b i).trans_lt (hd i)),mul_pow]

lemma radius (S : Symmetries A) : ∃ r, 0 < r ∧ r ≤ S.r/2 ∧ ∀ i, r ≤ (B i).r := by
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨_,half_pos S.positive,le_rfl,fun i => isEmptyElim i⟩
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun i => (B i).r) univ_nonempty
  exact ⟨_,lt_min (half_pos S.positive) (B i).positive,min_le_left ..,
    fun j => (min_le_right ..).trans (hi j (mem_univ _))⟩

theorem symmetry (h : Joined A) (S : Symmetries A) (a b : A) (i : ι) :
    P.e (S.flip a b) i = (B i).flip (P.e a i) (P.e b i) := by
  obtain ⟨r,hr,hr',hi⟩ := radius B S
  have he : S.flip a = P.mirror B a := by
    refine LocalMetric.unique h hr (S.unique.shrink (by linarith)) (fun x y _ =>
      (S.isometry _).dist_eq _ _) (fun x y _ => P.mirror_dist B a x y) a ?_
    intro x hx
    refine S.reverse _ _ _ (by linarith) ?_ (P.mirror_local B a x (fun j => hx.trans_le (hi j)))
    have hg := P.mirror_dist B a a x
    simpa [mirror] using hg
  rw [he,mirror,Equiv.apply_symm_apply]

end MetricProduct
end
end PolarHeat
