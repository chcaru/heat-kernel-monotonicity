/-
Euclidean trace and time derivative after removing the leading heat pulse.
-/
import PolarHeat.ReversePulse
import PolarHeat.LogVector
import PolarHeat.OffProfile

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable [FiniteDimensional ℝ V] {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

def euclidean (f : V → ℝ) (x : V) := ∑ i, let v := stdOrthonormalBasis ℝ V i; second f x v v

lemma euclidean_pulse (hf : ContDiffAt ℝ 2 f x) (n t : ℝ) :
    euclidean (fun y => f y * reversePulse n t y) x =
      reversePulse n t x * (euclidean f x + fderiv ℝ f x x / t +
        f x * (finrank ℝ V / (2*t) + heatPhase x / t^2)) := by
  let e := stdOrthonormalBasis ℝ V
  have h₁ : ∑ i, ⟪e i,x⟫ * (fderiv ℝ f x) (e i) = fderiv ℝ f x x := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fderiv ℝ f x) (e.sum_repr' x)
  have h₂ : ∑ i, ⟪x,e i⟫ * ⟪e i,x⟫ = ‖x‖^2 := by
    rw [e.sum_inner_mul_inner,real_inner_self_eq_norm_sq]
  have h₃ : ContDiffAt ℝ 2 (reversePulse n t) x :=
    (reversePulse_smooth _ _).contDiffAt.of_le (by decide)
  have he (i) : second (fun y => f y * reversePulse n t y) x (e i) (e i) =
      reversePulse n t x * second f x (e i) (e i) +
       (reversePulse n t x / t) * (⟪e i,x⟫ * fderiv ℝ f x (e i)) +
       (reversePulse n t x * f x / (4*t^2)) * (⟪x,e i⟫ * ⟪e i,x⟫) +
        reversePulse n t x * f x / (2*t) := by
    rw [second_product hf h₃,reversePulse_mixed,reversePulse_first,
      real_inner_self_eq_norm_sq,e.norm_eq_one,real_inner_comm (e i) x]
    ring
  unfold euclidean
  change ∑ i, second (fun y => f y * reversePulse n t y) x (e i) (e i) = _
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,h₁,h₂,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,heatPhase_eq]
  dsimp [e]
  ring

omit [FiniteDimensional ℝ V] in
lemma reversePulse_time (n : ℝ) (ht : 0 < t) (x : V) :
    HasDerivAt (fun s => reversePulse n s x)
      (reversePulse n t x * (n / t - heatPhase x / t^2)) t := by
  have hh := (Real.hasDerivAt_rpow_const (p := n) (Or.inl ht.ne')).fun_mul
    (((hasDerivAt_id' t).inv ht.ne').mul_const (heatPhase x)).exp
  convert hh using 1 <;> try rfl
  rw [reversePulse,Real.rpow_sub ht,Real.rpow_one,Pi.inv_apply]
  ring
end
end PolarHeat.Riemann
