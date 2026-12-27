/-
With positive additive period all ordered distances increase strictly.
A single image one period earlier excludes contact.
-/
import FirstFoot.GapTime
import FirstFoot.GapContact

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder.Solution

variable (A B : Solution)

theorem strict_of_order {n : ℕ} {T P : ℝ}
    (hn : 0 < n) (hm : ∀ t, 0 ≤ t → Monotone (step (A.X t) (B.X t)))
    (ht : 0 < T) (hp : 0 < P) (ha : Affine n P (step (A.X T) (B.X T))) :
    StrictMono (step (A.X T) (B.X T)) := by
  intro i j hij
  by_contra! he
  have htie := le_antisymm he (hm T ht.le hij.le)
  have hk : i-(n:ℤ) < i := by omega
  have hw : step (A.X T) (B.X T) (i-n) < step (A.X T) (B.X T) i := by
    have h := ha i (-1)
    rw [neg_one_mul,← sub_eq_add_neg,Int.cast_neg,Int.cast_one,neg_one_mul] at h
    linarith only [h,hp]
  have h := contact (A.strict T ht) (B.strict T ht) (A.law T ht) (B.law T ht)
    hij (hm T ht.le) htie hk hw
  let W := fun t => step (A.X t) (B.X t) i-step (A.X t) (B.X t) j
  let V := fun t => step (A.v t) (B.v t) i-step (A.v t) (B.v t) j
  have hv (t) (h : 0 < t) : HasDerivAt W (V t) t :=
    ((B.velocity i t h).fun_sub (A.velocity i t h)).fun_sub
      ((B.velocity j t h).fun_sub (A.velocity j t h))
  have hf : HasDerivAt V (step (A.F T) (B.F T) i-step (A.F T) (B.F T) j) T :=
    ((B.accel i T ht).fun_sub (A.accel i T ht)).fun_sub
      ((B.accel j T ht).fun_sub (A.accel j T ht))
  apply h.not_ge
  apply acceleration_at_max ht (show T < T+1 by linarith) _ hv hf
  intro t ht'
  change W t ≤ W T
  dsimp only [W]
  rw [htie,sub_self]
  exact sub_nonpos.mpr (hm t ht'.1 hij.le)

end GapOrder.Solution

namespace Trajectory

open GapOrder

variable {n : ℕ} (m : Trajectory n)

theorem forward_strict (hn : 0 < n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s))
    {a T : ℝ} (ha : 0 < a) (ht : 0 < T) :
    StrictMono (step (m.X T) (m.X (T+a))) := by
  have hm (t) (h : 0 ≤ t) :
      Monotone (step ((m.slide 0 le_rfl).X t) ((m.slide a ha.le).X t)) := by
    simp only [slide,add_zero]
    rcases h.eq_or_lt with rfl|h'
    · intro i j hij
      simp only [step,m.zero,zero_add,sub_zero]
      exact (m.row _ ha).strict.monotone hij
    · exact m.forward hn hl ha h'
  have hu := Solution.strict_of_order (m.slide 0 le_rfl) (m.slide a ha.le)
    hn hm ht (by linarith : 0 < 2*(T+a-(T+0)))
    (affine_step (m.row _ (by linarith : 0 < T+0)) (m.row _ (add_pos ht ha)))
  simpa only [slide,add_zero] using hu

theorem distance_strict (hn : 0 < n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s))
    {i j : ℤ} (hij : i < j) :
    StrictMonoOn (fun t => m.X t j-m.X t i) (Set.Ici 0) := by
  intro r hr t _ h
  dsimp only
  rcases eq_or_lt_of_le (show 0 ≤ r from hr) with rfl|h₀
  · rw [m.zero,m.zero,sub_self]
    exact sub_pos.mpr ((m.row t h).strict hij)
  have hu := m.forward_strict hn hl (sub_pos.mpr h) h₀ hij
  rw [add_sub_cancel] at hu
  unfold step at hu
  linarith only [hu]

end Trajectory

theorem Motion.spacing_strict {n : ℕ} {edge : ℕ} (m : Motion n edge) (i : ℤ) :
    StrictMonoOn (fun t => spacing (m.X t) i) (Set.Ici 0) :=
  m.trajectory.distance_strict (by have := m.degree; omega) m.position_ratio (by omega)

end
end HeatKernel.FirstFoot
