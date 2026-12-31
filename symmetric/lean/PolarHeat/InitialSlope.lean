/-
A decreasing radial profile has no positive partial derivative in the open simplex.
-/
import PolarHeat.ChamberClosure

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

lemma nonnegative_inner (hx : x ∈ cell c) (i) : 0 ≤ ⟪x,c.axis i⟫ := by
  have h := (panels_bounds (r := ‖c.axes 0‖^2/2) (by ring) x (cell_sub c hx) i).1
  rw [Coordinates.axes,real_inner_smul_left,real_inner_comm x] at h
  exact nonneg_of_mul_nonneg_right h (c.side_pos i)

theorem initial_sign {a : ℝ → ℝ} (ha : AntitoneOn a (Set.Ici 0))
    (h : ∀ x ∈ cell c, f x = a ‖x‖) (hx : x ∈ cell c) (i) :
    D (c.axis i) f x ≤ 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  · apply le_of_tendsto (fixed_line hf (c.axis i)).tendsto_slope_zero_right
    have hc : Continuous (fun t : ℝ => x+t • c.axis i) := by fun_prop
    have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t • c.axis i ∈ cell c :=
      (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually ((cell_open c).mem_nhds (by simpa using hx))
    filter_upwards [hm,self_mem_nhdsWithin] with t ht hp
    have hp' : 0 < t := hp
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul,h x hx,h _ ht]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp'.le) (sub_nonpos.mpr
      (ha (norm_nonneg _) (norm_nonneg _) ?_))
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,real_inner_smul_right]
    have := nonnegative_inner hx i
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · simp [D,fderiv_zero_of_not_differentiableAt hf]
end
end PolarHeat.Chamber
