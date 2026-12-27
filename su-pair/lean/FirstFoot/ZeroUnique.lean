/-
Two labeled products at one time must agree, including their integer origin.
-/
import FirstFoot.ZeroAlternate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m r σ : ℕ} {T y : ℝ} {X Y : ℤ → ℝ} {ht : 0 < T}

theorem unique_labels {n : ℕ} (ht : 0 < T)
    (h : OrderedLift n T X) (k : OrderedLift n T Y)
    (hts : trace n X = trace n Y) (hxy : ∀ i, ∃ j, Y j = X i) : X = Y := by
  funext i
  have hn : 0 < n := h.degree_pos ht
  choose a ha using fun j : ℕ => hxy (j+i)
  have hs : ∀ j ∈ range (n-1), a j < a (j+1) := by
    intro j _
    rw [← k.strict.lt_iff_lt,ha,ha]
    exact h.strict (by omega)
  have hw : a (n-1) < a 0+n := by
    rw [← k.strict.lt_iff_lt,k.shift,ha,ha,← h.shift]
    apply h.strict
    omega
  have he : trace n (fun j => X (j+i)) = trace n (fun j => Y (j+a 0)) := by
    apply sum_congr rfl
    intro j hj
    simpa only [consecutive_labels hn hs hw j (mem_range.mp hj)] using (ha j).symm
  rw [shift_trace h,shift_trace k,hts,add_right_inj] at he
  have hi : i = a 0 := by exact_mod_cast mul_left_cancel₀ (by positivity : 2*T ≠ 0) he
  simpa only [Nat.cast_zero,zero_add,← hi] using (ha 0).symm

theorem Roots.unique (h : Roots m r σ y ht X) (k : Roots m r σ y ht Y) : X = Y := by
  exact unique_labels ht h.row k.row (h.trace_sum.trans k.trace_sum.symm)
    (fun i => (k.detects (X i)).mp ((h.detects _).mpr ⟨_,rfl⟩))

def Good (m r : ℕ) (y : ℝ) :=
  ∀ t, 0 < t → Alternates (m+r) t ((bank m (m+r) y r).eval t)

theorem Good.row (h : Good m r y) (hn : 0 < m+r) :
    ∃ P : Jets.Path (m+r), ∀ t (hp : 0 < t), Roots m r (m+r+1) y hp (P.X t) := by
  have hh (t : ℝ) : ∃ X, (∀ ht : 0 < t, Roots m r (m+r+1) y ht X) ∧
      (t = 0 → ∀ i, X i = 0) := by
    by_cases ht : 0 < t
    · obtain ⟨U,hu⟩ := at_time ht hn (h t ht)
      exact ⟨U,fun _ => hu,fun he => False.elim (ht.ne' he)⟩
    exact ⟨fun _ => 0,fun hp => False.elim (ht hp),fun _ _ => rfl⟩
  choose Z hZ hz using hh
  obtain ⟨P,hp⟩ := path hZ (hz 0 rfl)
  exact ⟨P,by rw [hp]; exact hZ⟩

end ThetaRows

end
end HeatKernel.FirstFoot
