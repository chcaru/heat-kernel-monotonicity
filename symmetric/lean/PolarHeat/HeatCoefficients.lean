/-
The smooth transport coefficients at every order and their finite time expansion.
-/
import PolarHeat.PrincipalTransport
import PolarHeat.LaplacianSum

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

def coeff (g : E → Form E) : ℕ → E → ℝ
  | 0 => principal g
  | n+1 => fun x => principal g x *
      moment n (fun y => delta g (coeff g n) y / principal g y) x

def approx (g : E → Form E) : ℕ → ℝ → E → ℝ
  | 0 => fun _ => principal g
  | n+1 => fun t x => approx g n t x + t^(n+1) * coeff g (n+1) x

def velocity (g : E → Form E) : ℕ → ℝ → E → ℝ
  | 0 => fun _ _ => 0
  | n+1 => fun t x => velocity g n t x + ((n:ℝ)+1)*t^n*coeff g (n+1) x

namespace Normalized
variable (h : Normalized g)
include h

lemma next_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => delta g f y / principal g y) :=
  (contDiff_iff_contDiffAt.mpr fun y =>
    delta_smooth h.smooth.contDiffAt (h.positive y) hf.contDiffAt).div h.principal_smooth
    (fun _ => (principal_pos _ _).ne')

theorem coeff_smooth (n : ℕ) : ContDiff ℝ ∞ (coeff g n) := by
  induction n with
  | zero => exact h.principal_smooth
  | succ n ih => exact h.principal_smooth.mul (moment_smooth (h.next_smooth ih) n)

theorem recurrence (n : ℕ) (x : E) :
    transport g (n+1) (coeff g (n+1)) x = delta g (coeff g n) x := by
  rw [coeff,h.step (h.next_smooth (h.coeff_smooth n)),mul_div_cancel₀ _ (principal_pos _ _).ne']

theorem approx_smooth (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (approx g n)) := by
  induction n with
  | zero => exact h.principal_smooth.comp contDiff_snd
  | succ n ih => exact ih.add ((contDiff_fst.pow _).mul ((h.coeff_smooth _).comp contDiff_snd))

theorem approx_slice (n : ℕ) (t : ℝ) : ContDiff ℝ ∞ (approx g n t) :=
  (h.approx_smooth n).comp (contDiff_const.prodMk contDiff_id)

theorem velocity_smooth (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (velocity g n)) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact ih.add ((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((h.coeff_smooth _).comp contDiff_snd))

end Normalized

theorem approx_time (g : E → Form E) (n : ℕ) (t : ℝ) (x : E) :
    HasDerivAt (fun r => approx g n r x) (velocity g n t x) t := by
  induction n with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    simpa [velocity,approx] using! ih.add ((hasDerivAt_pow (n+1) t).mul_const (coeff g (n+1) x))

@[simp] theorem approx_zero (g : E → Form E) (n : ℕ) (x : E) :
    approx g n 0 x = principal g x := by
  induction n <;> simp [approx, *]
end
end PolarHeat.Geometry
