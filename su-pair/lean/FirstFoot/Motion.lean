/-
Gap bounds for a Calogero–Moser trajectory. The endpoint conditions are
specified on the whole half-line. They impose no rate of approach.
-/
import FirstFoot.Acceleration

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def foot (n : ℕ) : ℝ := 1/((n:ℝ)-1)

/-- A turn on the segment ending at the projection of a left inner edge.
The optional index defaults to the first such edge. -/
structure EdgeTurn (n : ℕ) (edge : ℕ := 1) where
  val : ℝ
  pos : 0 < val
  le_projection : val ≤ (edge:ℝ)/((n:ℝ)-1)
  index : 2*edge+2 ≤ n

namespace EdgeTurn

variable {n edge : ℕ}

def projection (hn : 4 ≤ n) : EdgeTurn n where
  val := foot n
  pos := by
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_pos.mpr (by linarith)
  le_projection := by simp [foot]
  index := hn

theorem le_foot (D : EdgeTurn n) : D.val ≤ foot n := by
  simpa only [foot,Nat.cast_one] using D.le_projection

theorem scaled_index (D : EdgeTurn n edge) (hn : 4 ≤ n) :
    ((n:ℝ)-1)*D.val ≤ edge := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_comm _ _).trans_le ((le_div_iff₀
    (show (0:ℝ) < n-1 by linarith)).mp D.le_projection)

theorem scaled (D : EdgeTurn n) (hn : 4 ≤ n) : ((n:ℝ)-1)*D.val ≤ 1 := by
  simpa only [Nat.cast_one] using D.scaled_index hn

theorem index_pos (D : EdgeTurn n edge) (hn : 4 ≤ n) : 0 < edge := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (mul_pos (by linarith : (0:ℝ) < n-1) D.pos).trans_le (D.scaled_index hn)

theorem half (D : EdgeTurn n edge) (hn : 4 ≤ n) : 2*D.val < 1 := by
  have hi : 2*(edge:ℝ)+2 ≤ n := by exact_mod_cast D.index
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  apply lt_of_mul_lt_mul_left _ (by linarith : (0:ℝ) ≤ n-1)
  linarith only [hi,D.scaled_index hn]

end EdgeTurn

def baseSpeed (n : ℕ) (D : ℝ) (i : ℤ) : ℝ := (2*i+1+2*D)/n

/-- Analytic data of the zero trajectory at 0 < D ≤ edge/(n-1).
Positions and velocities have been extended to T = 0 by continuity. -/
structure Motion (n : ℕ) (edge : ℕ := 1) where
  turn : EdgeTurn n edge
  X : ℝ → ℤ → ℝ
  v : ℝ → ℤ → ℝ
  F : ℝ → ℤ → ℝ
  row : ∀ t, 0 < t → PeriodRow n t (X t)
  law : ∀ t, 0 < t → ForceLaw (X t) (F t)
  cont : ∀ i, ContinuousOn (fun t => X t i) (Ici 0)
  cont_v : ∀ i, ContinuousOn (fun t => v t i) (Ici 0)
  zero : ∀ i, X 0 i = 0
  initial : ∀ i, v 0 i = baseSpeed n turn.val i
  terminal : ∀ i : ℤ, 0 ≤ i → i < n →
    Tendsto (fun t => X t i/t) atTop (𝓝 (if i = n-1 then 1+2*turn.val else 1))
  velocity : ∀ i t, 0 < t → HasDerivAt (fun s => X s i) (v t i) t
  accel : ∀ i t, 0 < t → HasDerivAt (fun s => v s i) (F t i) t

namespace Motion

variable {n edge : ℕ} (m : Motion n edge)

include m in
theorem degree : 4 ≤ n := (m.row 1 one_pos).degree

theorem flat (i : ℤ) (hi : 0 ≤ i) (hi' : i < n-1) :
    Tendsto (fun t => m.X t i/t) atTop (𝓝 1) := by
  simpa [hi'.ne] using m.terminal i hi (by omega)

theorem gap_drift :
    Tendsto (fun t => gap (m.X t)/t) atTop (𝓝 0) := by
  have := m.degree
  simpa only [gap, sub_div, sub_self] using
    (m.flat 1 (by decide) (by omega)).sub (m.flat 0 (by decide) (by omega))

theorem span_drift :
    Tendsto (fun t => spanGap n (m.X t)/t) atTop (𝓝 0) := by
  have := m.degree
  simpa only [spanGap, sub_div, sub_self] using
    (m.flat (n-2) (by omega) (by omega)).sub (m.flat 1 (by decide) (by omega))

theorem dgap (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => gap (m.X s)) (gap (m.v t)) t :=
  (m.velocity 1 t ht).fun_sub (m.velocity 0 t ht)

theorem dspan (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => spanGap n (m.X s)) (spanGap n (m.v t)) t :=
  (m.velocity (n-2) t ht).fun_sub (m.velocity 1 t ht)

/-- A positive acceleration on the forbidden side gives an all-time estimate. -/
theorem gap_bound (a b : ℝ) (hb : 0 ≤ b)
    (ha : ∀ t, 0 < t → a*spanGap n (m.X t) + b < gap (m.X t) →
      0 < gap (m.F t) - a*spanGap n (m.F t)) :
    ∀ t, 0 < t → gap (m.X t) ≤ a*spanGap n (m.X t)+b := by
  have hd : Tendsto (fun t : ℝ => (gap (m.X t)-a*spanGap n (m.X t)-b)/t)
      atTop (𝓝 0) := by
    simpa only [sub_div, mul_div_assoc, mul_zero, sub_zero, id_eq] using
      (m.gap_drift.sub (m.span_drift.const_mul a)).sub (tendsto_const_nhds.div_atTop
        (f := fun _ : ℝ => b) tendsto_id)
  have h := barrier (w := fun t => gap (m.X t)-a*spanGap n (m.X t)-b)
    (v := fun t => gap (m.v t)-a*spanGap n (m.v t))
    (f := fun t => gap (m.F t)-a*spanGap n (m.F t))
    ((((m.cont 1).sub (m.cont 0)).sub
      (continuousOn_const.mul ((m.cont (n-2)).sub (m.cont 1)))).sub continuousOn_const)
    (by simp [gap, spanGap, m.zero, hb]) hd
    (fun t ht => ((m.dgap t ht).fun_sub ((m.dspan t ht).const_mul a)).sub_const b)
    (fun t ht => ((m.accel 1 t ht).fun_sub (m.accel 0 t ht)).fun_sub
      (((m.accel (n-2) t ht).fun_sub (m.accel 1 t ht)).const_mul a))
    (fun t ht hw => ha t ht (by linarith))
  intro t ht
  linarith only [h t ht]

end Motion

end
end HeatKernel.FirstFoot
