/-
A uniform positive gap on compact time intervals away from zero. The
lower bound extends to every pair of labels on the infinite lift.
-/
import FirstFoot.Ordered

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def Separated (X : ℤ → ℝ) (d : ℝ) : Prop :=
  ∀ i j : ℤ, i ≤ j → ((j:ℝ)-i)*d ≤ X j-X i

theorem separated_of_steps {X : ℤ → ℝ} {d : ℝ} (h : ∀ i : ℤ, d ≤ X (i+1)-X i) :
    Separated X d := by
  intro i j hij
  have h' (k : ℕ) : (k:ℝ)*d ≤ X (i+k)-X i := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc]
      linarith only [h (i+k),ih]
  have he := h' (j-i).toNat
  rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (sub_nonneg.mpr hij),
    Int.cast_sub,add_sub_cancel] at he
  exact he

theorem OrderedLift.step_mod {T : ℝ} {X : ℤ → ℝ} {n : ℕ} (hr : OrderedLift n T X)
    (i : ℤ) : X (i%n+1)-X (i%n) = X (i+1)-X i := by
  have h1 := hr.shift_int (i%n+1) (i/n)
  have h2 := hr.shift_int (i%n) (i/n)
  have he : i%n+(i/n)*n=i := by rw [Int.emod_def]; ring
  rw [show i%n+1+(i/n)*n=i+1 by linarith] at h1
  rw [he] at h2
  linarith

theorem Trajectory.separated {n : ℕ} (m : Trajectory n) (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ d > 0, ∀ t ∈ Set.Icc a b, Separated (m.X t) d := by
  let step := fun (i : ℤ) t => m.X t (i+1)-m.X t i
  have hc (i : ℤ) : ContinuousOn (step i) (Set.Icc a b) :=
    ((m.cont (i+1)).sub (m.cont i)).mono (fun _ h => ha.le.trans h.1)
  have hsel (i : ℤ) := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) (hc i)
  choose r hr hm using hsel
  obtain ⟨i,_,hi⟩ := (Ico (0:ℤ) n).exists_min_image (fun k => step k (r k))
    ⟨0,mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨step i (r i), sub_pos.mpr
    ((m.row _ (ha.trans_le (hr i).1)).strict (show i < i+1 by omega)), ?_⟩
  intro t ht
  apply separated_of_steps
  intro k
  rw [← (m.row t (ha.trans_le ht.1)).step_mod k]
  have h := hi (k%n) (mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega)⟩)
  exact h.trans (hm _ ht)

theorem PeriodRow.step_mod {T : ℝ} {X : ℤ → ℝ} {n : ℕ} (hr : PeriodRow n T X)
    (i : ℤ) : X (i%n+1)-X (i%n) = X (i+1)-X i := hr.toOrderedLift.step_mod i

theorem Motion.separated {n edge : ℕ} (m : Motion n edge) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ d > 0, ∀ t ∈ Set.Icc a b, Separated (m.X t) d :=
  m.trajectory.separated (by have := m.degree; omega) ha hab

end
end HeatKernel.FirstFoot
