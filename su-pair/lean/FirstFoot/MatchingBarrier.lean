/-
Exclude contact as well as crossing for a finite family of label matches.
-/
import FirstFoot.ExtraLeft

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n m j i : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

theorem compare (A : Trajectory n) (B : Trajectory m) (ha : A.flatEnd) (hb : B.flatEnd)
    (p : ℕ) (I J : ℕ → ℕ)
    (hI : ∀ i, i < p → I i < n) (hJ : ∀ i, i < p → J i < m)
    (hp : ∀ i, i < p → ∀ t, 0 < t → A.X t (I i) ≤ B.X t (J i) →
      (∀ l, l < p → B.X t (J l)-A.X t (I l) ≤ B.X t (J i)-A.X t (I i)) →
      A.F t (I i) < B.F t (J i))
    (hi : i < p) (ht : 0 < T) : B.X T (J i) < A.X T (I i) := by
  let w := fun i : ℕ => fun t => B.X t (J i)-A.X t (I i)
  let v := fun i : ℕ => fun t => B.v t (J i)-A.v t (I i)
  let f := fun i : ℕ => fun t => B.F t (J i)-A.F t (I i)
  have h₀ (i) : w i 0 = 0 := by simp [w,A.zero,B.zero]
  have hv (i t) (h : 0 < t) : HasDerivAt (w i) (v i t) t :=
    (B.velocity _ _ h).fun_sub (A.velocity _ _ h)
  have hf (i t) (h : 0 < t) : HasDerivAt (v i) (f i t) t :=
    (B.accel _ _ h).fun_sub (A.accel _ _ h)
  have hw : ∀ i ∈ range p, ∀ t, 0 < t → w i t ≤ 0 := by
    refine family_barrier _ w v f (fun i _ => (B.cont _).sub (A.cont _))
      (fun i _ => (h₀ i).le) ?_ (fun i _ => hv i) (fun i _ => hf i) ?_
    · intro l hl ε hε
      have hj := hJ l (mem_range.mp hl)
      have hk := hI l (mem_range.mp hl)
      have hc := (hb (J l) (by omega) (by omega)).sub (ha (I l) (by omega) (by omega))
      rw [sub_self] at hc
      simpa only [w,sub_div] using hc.eventually (eventually_lt_nhds hε)
    · intro l hl t h hpos hm
      exact sub_nonneg.mpr (hp l (mem_range.mp hl) t h (sub_nonneg.mp hpos.le)
        (fun k hk => hm k (mem_range.mpr hk))).le
  by_contra! he
  have hg : 0 < f i T := sub_pos.mpr (hp i hi T ht he fun l hl =>
    (hw l (mem_range.mpr hl) T ht).trans (sub_nonneg.mpr he))
  apply hg.not_ge
  apply acceleration_at_max ht (show T < T+1 by linarith) _ (hv i) (hf i T ht)
  intro t he'
  change w i t ≤ w i T
  refine le_trans ?_ (sub_nonneg.mpr he)
  rcases he'.1.eq_or_lt with h|h
  · rw [← h,h₀]
  exact hw i (mem_range.mpr hi) t h

end Interlace

end
end HeatKernel.FirstFoot
