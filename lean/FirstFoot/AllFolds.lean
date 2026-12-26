/-
One terminal profile for every integer or half-integer center in the
range [-1/2,(n-2)/2]. In particular no enumeration of reflection types
or separate parity argument is required.
-/
import FirstFoot.Fold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def profile (n : ℕ) (D : ℝ) (a i : ℤ) : ℝ :=
  if i ≤ a then 1 else if i = a+1 then (if a = n-2 then 2*D else D) else 0

theorem foot_range {n : ℕ} (hn : 4 ≤ n) : 0 < foot n ∧ 2*foot n < 1 := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < n-1 := by linarith
  unfold foot
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hn1]
  linarith

theorem profile_anti {n : ℕ} {edge : ℕ} (D : EdgeTurn n edge) (hn : 4 ≤ n) (a : ℤ) :
    Antitone (profile n D.val a) := by
  intro i j hij
  have hp := D.pos
  have h2 := D.half hn
  unfold profile
  split_ifs <;> first | omega | linarith

namespace Motion

variable {n : ℕ} {T : ℝ} {edge : ℕ} (m : Motion n edge)

theorem terminal_left (i : ℤ) (hi : -(n:ℤ) ≤ i) (hi' : i < 0) :
    Tendsto (fun t => m.X t i/t) atTop
      (𝓝 ((if i = -1 then 1+2*m.turn.val else 1) - 2)) := by
  have h := m.terminal (i+n) (by omega) (by omega)
  simp only [show i+(n:ℤ) = n-1 ↔ i = -1 by omega] at h
  refine (h.sub (tendsto_const_nhds (x := (2:ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [(m.row t ht).shift]
  field_simp
  ring

theorem terminal_center {a : ℤ} (ha : -1 ≤ a) (ha' : a ≤ n-2)
    (i : ℤ) (hi : i ∈ representatives n a) :
    Tendsto (fun t => pairCenter (m.X t) a i / t) atTop (𝓝 (profile n m.turn.val a i)) := by
  rw [mem_reps] at hi
  have hn := m.degree
  have hx := m.terminal i (by omega) (by omega)
  have he (t : ℝ) :
      pairCenter (m.X t) a i / t = (m.X t i/t + m.X t (a-i)/t)/2 := by
    rw [pairCenter, div_right_comm, add_div]
  simp_rw [he]
  by_cases h : i ≤ a
  · have hy := m.flat (a-i) (by omega) (by omega)
    rw [if_neg (by omega)] at hx
    simpa [profile, h, show ((1:ℝ)+1)/2 = 1 by norm_num] using (hx.add hy).div_const 2
  · have hy := m.terminal_left (a-i) (by omega) (by omega)
    convert (hx.add hy).div_const 2 using 2
    unfold profile
    split_ifs <;> first | omega | ring

/-- The full center order through every left projection. -/
theorem folded {a : ℤ} (ha : -1 ≤ a) (ha' : a ≤ n-2) (ht : 0 < T) :
    Folded n (m.X T) a :=
  m.reflect (profile n m.turn.val a) (m.terminal_center ha ha')
    ((profile_anti m.turn m.degree a).antitoneOn _) ht

end Motion

end
end HeatKernel.FirstFoot
