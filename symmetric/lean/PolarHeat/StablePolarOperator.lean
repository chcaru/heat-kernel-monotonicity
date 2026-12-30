/-
The extended polar Laplacian preserves periodicity and all Weyl invariants.
-/
import PolarHeat.SmoothPolarOperator
import PolarHeat.RootMass
import PolarHeat.OrthogonalCoefficient

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Stratum
variable {f g : V → ℝ}

variable [Fintype ι] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma periodic_cot (p : CentralForm R L) (i : ι) (hz : z ∈ L) (x : V) :
    ((R i).phase (x-z)).cot = ((R i).phase x).cot ∧
    ((R i).Singular (x-z) ↔ (R i).Singular x) := by
  obtain ⟨n,hn⟩ := p.upper i z hz
  have h₁ : (-1:ℝ)^n ≠ 0 := by exact zpow_ne_zero _ (by norm_num)
  simp only [Factor.Singular,Factor.phase,inner_sub_right,hn,mul_sub,mul_comm Real.pi (n:ℝ),
    cot_eq_cos_div_sin,sin_sub_int_mul_pi,cos_sub_int_mul_pi]
  exact ⟨mul_div_mul_left _ _ h₁,mul_eq_zero.trans (or_iff_right h₁)⟩

lemma SmoothFlat.periodic_op (h : SmoothFlat R L f) (p : CentralForm R L) :
    Periodic L (radialOp R f) := by
  intro x z hz
  unfold radialOp
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · let a := stdOrthonormalBasis ℝ V i
    have he := d_period (smoothD h.smooth a) (d_period h.smooth h.periodic a) a x z hz
    rw [DD h.smooth,DD h.smooth] at he
    exact he
  rw [(periodic_cot p i hz x).1]
  exact congrArg (_ * ·) (d_period h.smooth h.periodic (R i).a x z hz)

omit [FiniteDimensional ℝ V] in
lemma free_ext (p : CentralForm R L) (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ x, Free R x → f x = g x) : f = g := by
  funext x
  exact closure_minimal (s := {x | Free R x}) (t := {x | f x = g x})
    (fun y hy => hh y hy) (isClosed_eq hf hg) (free_dense p x)

theorem SmoothFlat.op (h : SmoothFlat R L f) (p : CentralForm R L) (w : Weyl R) :
    SmoothFlat R L (regularOp R f) := by
  have hc := (h.op_smooth p).continuous
  refine ⟨h.op_smooth p,?_,?_⟩
  · intro x z hz
    refine congrFun (free_ext p (hc.comp (continuous_id.sub continuous_const)) hc ?_) x
    intro y hy
    have hu : Free R (y-z) := fun i => mt (periodic_cot p i hz y).2.mp (hy i)
    rw [Function.comp_apply,Pi.sub_apply,id_eq,regularOp_eq h.smooth hu,
      regularOp_eq h.smooth hy,h.periodic_op p y z hz]
  intro k x
  have hp := p.permutes (group.invariant w k)
  refine congrFun (free_ext p (hc.comp k.val.continuous) hc ?_) x
  intro y hy
  have hd : ContDiff ℝ 2 f := by simpa using contDiff_infty.mp h.smooth 2
  rw [Function.comp_apply,regularOp_eq h.smooth (hp.free hy),regularOp_eq h.smooth hy,
    ← hp.radial hd,show f ∘ k.val = f from funext (h.invariant k)]
end
end PolarHeat.Harmonic
