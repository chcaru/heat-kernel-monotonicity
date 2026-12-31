/-
A nearest lattice point to an interior point satisfies every allowed panel inequality.
-/
import PolarHeat.RadialEnergyLaw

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

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

variable {L : Submodule ℤ V}

omit [FiniteDimensional ℝ V] in
lemma near_panel (ha : w.Allowed L) (hx : w.cut < ⟪w.n,x⟫) (hy : Nearest L x y) :
    w.Holds y := by
  by_contra hn
  have hy' : ⟪w.n,y⟫ < w.cut := lt_of_not_ge hn
  let a := 2 * (w.cut - ⟪w.n,y⟫) / ‖w.n‖ ^ 2
  have h₀ : 0 < ‖w.n‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr (fun he => by simp [he,Mirror.cut] at hx)) _
  have hp : 0 < a := div_pos (by linarith) h₀
  have he : a * ‖w.n‖ ^ 2 = 2 * (w.cut - ⟪w.n,y⟫) := div_mul_cancel₀ _ h₀.ne'
  have h := hy.2 (w.flip y) (L.add_mem (ha.2 y hy.1) ha.shift)
  rw [w.flip_eq,← sub_sub,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real (x-y),
    real_inner_smul_right,real_inner_comm w.n (x-y),inner_sub_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs] at h
  change ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - 2 * (a * (⟪w.n,x⟫ - ⟪w.n,y⟫)) +
    a ^ 2 * ‖w.n‖ ^ 2 at h
  nlinarith [congrArg (a * ·) he,mul_pos hp (sub_pos.mpr hx)]
end
end PolarHeat.Chamber
