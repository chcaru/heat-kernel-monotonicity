/-
A rule of signs for real exponential sums with ordered sign classes.
-/
import FirstFoot.RayChain

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

variable {ι : Type*} [LinearOrder ι]

def expSum (S : Finset ι) (r c : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ S, c i * exp (r i*x)

def delta (r c : ι → ℝ) (p : ℝ) (i : ι) := (r i-p)*c i

omit [LinearOrder ι] in
theorem tilted (S : Finset ι) (r c : ι → ℝ) (p : ℝ) :
    Shift p (expSum S r c) (expSum S r (delta r c p)) := by
  intro x
  have hd := HasDerivAt.fun_sum (u := S) (A := fun i w => c i * exp (r i*w))
    (A' := fun i => c i*(exp (r i*x)*(r i*1))) fun i _ =>
      (((hasDerivAt_id' x).const_mul _).exp.const_mul _)
  refine ((((hasDerivAt_id' x).const_mul (-p)).exp).mul hd).congr_deriv ?_
  unfold expSum delta
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

structure Grades (S : Finset ι) (c : ι → ℝ) (h : ι → ℤ) (m n : ℤ) : Prop where
  order : MonotoneOn h S
  mem : ∀ i ∈ S, m ≤ h i ∧ h i ≤ n
  sign : ∀ i ∈ S, 0 ≤ parity (h i)*c i

variable {S : Finset ι} {r c : ι → ℝ} {h : ι → ℤ} {m n j : ℤ} {x : ℝ}

theorem Grades.split (G : Grades S c h m n) (hr : MonotoneOn r S) :
    ∃ p, ∀ i ∈ S, (h i = m → r i ≤ p) ∧ (m < h i → p ≤ r i) := by
  classical
  by_cases he : (S.filter fun i => h i = m).Nonempty
  · obtain ⟨k,hk,hmax⟩ := exists_max_image _ r he
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    refine ⟨r k, fun i hi => ⟨fun hh => hmax i (mem_filter.mpr ⟨hi,hh⟩), fun hh => ?_⟩⟩
    exact hr hk hi (le_of_not_gt fun hh' => hh.not_ge ((G.order hi hk hh'.le).trans_eq hk'))
  by_cases hs : S.Nonempty
  · obtain ⟨k,_,hk⟩ := exists_min_image S r hs
    exact ⟨r k,fun i hi => ⟨fun hh => (he ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩).elim,fun _ => hk i hi⟩⟩
  exact ⟨0,fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem Grades.reduce (G : Grades S c h m n) (hr : MonotoneOn r S) (hm : m < n) :
    ∃ p, Grades S (delta r c p) (fun i => max (m+1) (h i)) (m+1) n := by
  obtain ⟨p,hp⟩ := G.split hr
  refine ⟨p,fun i hi j hj hij => max_le_max le_rfl (G.order hi hj hij),
    fun i hi => ⟨le_max_left _ _,max_le (by omega) (G.mem _ hi).2⟩,fun i hi => ?_⟩
  have hc := G.sign _ hi
  rcases (G.mem _ hi).1.eq_or_lt with he|he
  · rw [← he,max_eq_left (by omega),next,delta]
    rw [← he] at hc
    linarith only [mul_nonneg (sub_nonneg.mpr ((hp i hi).1 he.symm)) hc]
  rw [max_eq_right (by omega),delta]
  linarith only [mul_nonneg (sub_nonneg.mpr ((hp i hi).2 he)) hc]

theorem Chain.one {f : ℝ → ℝ} (C : Chain f m j x) (hf : ∀ u, 0 ≤ parity m * f u) : j = m := by
  induction C with
  | start => rfl
  | @append i u v _ _ h ih =>
    rw [ih,next,neg_mul] at h
    exact (h.not_ge (neg_nonpos.mpr (hf v))).elim

theorem Grades.singleton (G : Grades S c h m m) (r : ι → ℝ) (x : ℝ) :
    0 ≤ parity m * expSum S r c x := by
  rw [expSum,mul_sum]
  refine sum_nonneg fun i hi => ?_
  rw [← mul_assoc, le_antisymm (G.mem i hi).1 (G.mem i hi).2]
  exact mul_nonneg (G.sign i hi) (exp_pos _).le

theorem Grades.bound (G : Grades S c h m n) (hr : MonotoneOn r S) (hm : m ≤ n)
    (C : Chain (expSum S r c) m j x) : j ≤ n := by
  suffices ∀ N : ℕ, ∀ (u : ℤ) (b : ι → ℝ) (k : ι → ℤ) (z : ℝ),
      u ≤ n → n-u ≤ N → Grades S b k u n → Chain (expSum S r b) u j z → j ≤ n by
    exact this (n-m).toNat m c h x hm (by omega) G C
  intro N
  induction N with
  | zero =>
    intro u b k z hu hd hg hc
    have he : u = n := by omega
    subst u
    exact (hc.one (hg.singleton r)).le
  | succ N ih =>
    intro u b k z hu hd hg hc
    rcases hu.eq_or_lt with he|he
    · subst u
      exact (hc.one (hg.singleton r)).le
    obtain ⟨p,hp⟩ := hg.reduce hr he
    rcases hc.shorten (tilted S r b p) with h'|⟨v,_,hv⟩
    · omega
    exact ih (u+1) _ _ v (by omega) (by omega) hp hv


end RayCount

end
end HeatKernel.FirstFoot
