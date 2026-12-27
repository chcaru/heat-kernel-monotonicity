/-
Terminal gap tests for arbitrary ordered solutions and the unconditional
ranking of arcs in the marked family. All lengths are written as differences.
-/
import FirstFoot.ArcRank
import FirstFoot.GapDichotomy

open HeatKernel.FirstFoot Real Filter
open scoped Topology

namespace ArcStatement

theorem terminal {n : ℕ} (hn : 0 < n) (X v F : ℝ → ℤ → ℝ)
    (hc : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0))
    (hz : ∀ i, X 0 i = 0)
    (ho : ∀ t, 0 < t → StrictMono (X t))
    (hp : ∀ t, 0 < t → ∀ i, X t (i+n) = X t i+2*t)
    (hv : ∀ i t, 0 < t → HasDerivAt (fun u => X u i) (v t i) t)
    (ha : ∀ i t, 0 < t → HasDerivAt (fun u => v u i) (F t i) t)
    (hf : ∀ t, 0 < t → ∀ i, HasSum (fun j =>
      cosh ((X t j-X t i)/2)/sinh ((X t j-X t i)/2)^3) (F t i))
    (A : ℤ → ℝ) (hl : ∀ i, Tendsto (fun t => X t i/t) atTop (𝓝 (A i))) (a : ℤ) :
    let check := ∀ i k : ℤ, i < k → k < i+n → i+k+1=a → A (k+1)-A k ≤ A (i+1)-A i
    (check ↔ ∀ t, 0 < t → ∀ i k : ℤ, i < k → k < i+n → i+k+1=a →
      X t (k+1)-X t k ≤ X t (i+1)-X t i) ∧
    (check → ∀ t, 0 < t → ∀ i k l : ℤ, i < k → k < i+n → 0 < l → l < n → i+k+l=a →
      X t (k+l)-X t k ≤ X t (i+l)-X t i ∧
      (X t (k+l)-X t k = X t (i+l)-X t i ↔
        ∀ s, A (s+1)-A s = A (a-s-1+1)-A (a-s-1))) := by
  let m : Trajectory n :=
    ⟨X,v,F,fun t h => ⟨ho t h,hp t h⟩,hf,hc,hz,hv,ha⟩
  refine ⟨?_,fun h _ ht _ _ _ hik hki h0 h1 he => m.arc_dichotomy hl hn h ht hik hki h0 h1 he⟩
  exact ⟨fun h t ht => ArcRank.test_iff.mpr ((m.fold_iff hl).mpr h t ht),
    fun h => (m.fold_iff hl).mp (fun t ht => ArcRank.test_iff.mp (h t ht))⟩

theorem ranking {n j : ℕ} (m : Motion n j) {t : ℝ} (ht : 0 < t) {i k l : ℤ}
    (hik : i < k) (hki : k < i+n) (h0 : 0 < l) (h1 : l < n) :
    (m.X t (k+l)-m.X t k < m.X t (i+l)-m.X t i ↔ (i+k+l+1)%(2*n) < n) ∧
    (m.X t (i+l)-m.X t i < m.X t (k+l)-m.X t k ↔ (n:ℤ) ≤ (i+k+l+1)%(2*n)) :=
  ArcRank.fixed_rank m ht hik hki h0 h1

#print axioms terminal
#print axioms ranking

end ArcStatement
