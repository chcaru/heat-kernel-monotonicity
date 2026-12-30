/-
Extend a time-one eigenvector to all strictly positive times by dyadic approximation.
-/
import PolarHeat.SymmetricDiffusion

open Filter Module Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Diffusion
variable {T : ℝ → H →L[ℝ] H} (d : Diffusion T) {s t a b : ℝ} {x y : H}
include d

omit [CompleteSpace H]

theorem dyadic (he : T 1 x = exp b • x) (n : ℕ) :
    T ((1/2:ℝ)^n) x = exp (b * (1/2:ℝ)^n) • x := by
  induction n with
  | zero => simpa
  | succ n ih =>
    apply d.halve (by positivity) (exp_pos _)
    rw [← exp_add,← mul_add,show (1/2:ℝ)^(n+1)+(1/2:ℝ)^(n+1) = (1/2:ℝ)^n by ring]
    exact ih

theorem repeat_time (ht : 0 < t) (he : T t x = exp (b*t) • x) (n : ℕ) :
    T ((n+1:ℝ)*t) x = exp (b*((n+1:ℝ)*t)) • x := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,d.add _ (by positivity) _ ht,he,map_smul,ih,
      smul_smul,mul_add,exp_add,mul_comm (exp (b*t))]

omit d in
theorem dyadic_approx (ht : 0 < t) :
    ∃ m : ℕ → ℕ, Tendsto (fun n => ((m n:ℝ)+1)*(1/2:ℝ)^n) atTop (𝓝 t) := by
  refine ⟨fun n => ⌊t / (1/2:ℝ)^n⌋₊,?_⟩
  have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hc : Tendsto (fun n : ℕ => t + (1/2:ℝ)^n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t) (f := atTop)).add hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := t)) hc
  · intro n
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < (1/2:ℝ)^n)).mp (Nat.lt_floor_add_one _)).le
  intro n
  dsimp
  rw [add_mul,one_mul]
  exact add_le_add_left ((le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))) _

theorem evolve (he : T 1 x = exp b • x) (ht : 0 < t) :
    T t x = exp (b*t) • x := by
  obtain ⟨m,hm⟩ := dyadic_approx ht
  have hl := ((d.strong x).continuousAt (isOpen_Ioi.mem_nhds ht)).tendsto.comp hm
  have hr := ((tendsto_const_nhds (x := b)).mul hm).rexp.smul (tendsto_const_nhds (x := x))
  refine tendsto_nhds_unique (hl.congr ?_) hr
  intro n
  exact d.repeat_time (by positivity) (d.dyadic he n) (m n)
end Diffusion
end
end PolarHeat
