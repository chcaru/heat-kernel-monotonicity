/-
Fourier expansion of the squared Vandermonde ensemble in arbitrary complex shift. The overall scale is independent of shift.
-/
import ClassicalGroups.CellBound

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Weyl

def E (n p : ℕ) (t : ℝ) (z : ℂ) :=
  (√((n:ℝ)*t/π):ℂ) * ∑' m : Fin n → ℤ, gaussian p t z m

def signal (p : ℕ) (t : ℝ) (k : ℤ) (m : Fin n → ℤ) :=
  (tilted p t m:ℂ) * character (offset m) k

def spectrum (n p : ℕ) (t : ℝ) (k : ℤ) :=
  ∑' m : Label n, signal p t k m.val

theorem signal_norm (p : ℕ) (t : ℝ) (k : ℤ) (m : Fin n → ℤ) :
    ‖signal p t k m‖ = ‖tilted p t m‖ := by
  rw [signal,norm_mul,character_norm,mul_one,Complex.norm_real]

theorem signal_sum (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    Summable (fun m : Label n => signal p t k m.val) :=
  ((tilted_sum ⟨0,hn⟩ ht p).norm.congr fun m => (signal_norm p t k m.val).symm).of_norm

theorem expand_cells (hn : 0 < n) (ht : 0 < t) (p : ℕ) (z : ℂ) :
    E n p t z = ∑' m : Label n, ∑' k : ℤ, harmonic (n*t) z k * signal p t k m.val := by
  rw [E,← (Equiv.ofBijective _ (cells hn)).tsum_eq]
  change _ * ∑' u : Label n × ℤ, gaussian p t z (unpack u) = _
  rw [(displaced_all ⟨0,hn⟩ ht z p).tsum_prod,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [Winding.split hn,tsum_mul_left]
  rw [mul_left_comm,theta_cell (by positivity),← tsum_mul_left]
  exact tsum_congr fun k => by rw [harmonic_shift,signal]; ring

theorem expand_ensemble (hn : 0 < n) (ht : 0 < t) (p : ℕ) (z : ℂ) :
    HasSum (fun k => harmonic (n*t) z k * spectrum n p t k) (E n p t z) := by
  let f (m : Label n) (k : ℤ) := harmonic (n*t) z k * signal p t k m.val
  have h : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    refine ((tilted_sum ⟨0,hn⟩ ht p).norm.mul_of_nonneg
      (harmonic_sum (show 0 < n*t by positivity) z).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun mk => ?_
    simp only [Function.uncurry,f,norm_mul,signal_norm,mul_comm]
  have he : (fun k => harmonic (n*t) z k * spectrum n p t k) =
      fun k => ∑' m : Label n, f m k := by
    ext k
    simp only [spectrum,f,tsum_mul_left]
  rw [he,expand_cells hn ht]
  exact h.prod_symm.prod.hasSum_iff.mpr h.tsum_comm

theorem offset_phase (hn : 0 < n) (m : Fin n → ℤ) (k : ℤ) :
    character (offset m) k =
      Transitions.root n k ^ ((∑ i, m i) - (Weyl.degree n:ℤ)) := by
  rw [root_power,character,Weyl.freq,Turns.phase,offset]
  congr 1
  push_cast
  rw [← Complex.ofReal_natCast (Weyl.degree n),degree_real]
  push_cast
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp


theorem spectrum_zero (b : Fin n) (ht : 0 < t) (k : ℤ) :
    spectrum n 0 t k = (density t (scalar b k):ℂ) := by
  have h := (full_sum ht (Transitions.lift b k)).div_const (n.factorial:ℂ)
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [density_lift b k ht,mul_div_cancel_left₀ _ hf] at h
  rw [spectrum,← h.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [signal,offset_phase (Fin.pos b),center_term,tilted,pow_zero,one_mul,Transitions.mass,
    Complex.ofReal_div,Complex.ofReal_natCast]
  ring
end
end HeatKernel.FirstFoot.Winding
