/-
The B₃ support bounds every nonzero Jacobi frequency.
-/
import PolarHeat.MatchedFrequencies
import PolarHeat.SignedData
import PolarHeat.AxisMultiplicity

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open PDE Real
variable [FiniteDimensional ℝ T] (h : M.Flat F)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : Type} [Fintype ι] {Q : ι → Factor W} {A : W ≃ₗᵢ[ℝ] F}
    (d : Dynkin.System Q) (g : JacobiFrame.RootMatch Q (M.roots h) A)

variable {ρ m : ℝ} {p : Fin 3 → W} (f : Dynkin.Signed.Data Q ρ (2*m) 0 m p)

include d f in
theorem tie_bound (x : W) (hx : x ∈ Dynkin.roots Q) : ‖x‖^2 ≤ 2*ρ := by
  have hp := f.pos
  rcases f.bound x hx with ⟨i,rfl|rfl⟩|⟨y,⟨i,rfl|rfl⟩,rfl⟩|⟨i,j,ne,rfl|rfl|rfl⟩
  · rw [f.norm_sq];linarith
  · rw [norm_neg,f.norm_sq];linarith
  · have ht := d.active.mpr hx
    rw [f.twice] at ht
    exact (lt_irrefl _ ht).elim
  · have ht := d.active.mpr hx
    rw [smul_neg,Dynkin.mult_neg,f.twice] at ht
    exact (lt_irrefl _ ht).elim
  · exact (f.size ne).le
  · exact (f.plus_sq ne).le
  · rw [norm_neg,f.plus_sq ne]

include d g f in
theorem tie_gap (v : F) (hv : 2*(π^2*ρ) < ‖v‖^2) : M.Missing v := by
  have hp := mul_pos (sq_pos_of_pos pi_pos) f.pos
  have ne : v ≠ 0 := by
    intro e
    rw [e,norm_zero] at hv
    linarith
  refine ⟨ne,?_⟩
  by_contra hn
  obtain ⟨j,hj⟩ := M.freq_size h ne hn
  obtain ⟨i,rfl⟩ := g.index.surjective j
  rw [hj,M.matched_radius h g] at hv
  have ht := tie_bound d f (Q i).a ⟨i,Or.inl rfl⟩
  linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg π)]
end SymmetricPair
end
end PolarHeat
