/-
Nonvanishing at the metric foot for every rank-three first level, including the tie.
-/
import PolarHeat.WholeLayer

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable {a b c x y z : V} {u v w t r m s : ℝ} {A : Packet V}
    {ι : Type} [Fintype ι] {R : ι → Factor V} {f : Fin 3 → V}


lemma edge (h : Chart (n := 2) r f) (t : ℝ) :
    let a := rescale r (f 0)
    let b := rescale r (f 1)
    let c := rescale r (f 2)
    let p := f 0 + t • direction f 1 2
    vector a b c p = 3*cos (2*π*t) ∧ product a b c p = -(cos (π*t))^3 := by
  simp +decide only [vector,sig,Z,product,spin,angle,inner_add_right,inner_neg_right,
    real_inner_smul_right,direction,h.dual,if_pos,if_neg]
  simp only [neg_zero,zero_add,add_zero,mul_one]
  rw [show π*(1+t*(-1)) = π-π*t by ring1,cos_pi_sub,show 2*(π-π*t) = -(2*π*t)+2*π by ring1,
    cos_add_two_pi,cos_neg]
  simp only [mul_assoc]
  constructor <;> ring1

variable {G : V → ℝ}

lemma slope (h : Chart (n := 2) r f) {α β γ : ℝ}
    (hs : ContDiff ℝ ∞ G)
    (hg : G = α • vector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) +
      β • product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) + γ • (1 : V → ℝ))
    (hn : β ≠ 8*α) : fderiv ℝ G (point f 1 2) (direction f 1 2) ≠ 0 := by
  have hv := fixed_line (hs.differentiable (by simp) (point f 1 2)) (direction f 1 2)
  have ht : (fun t : ℝ => G (point f 1 2+t • direction f 1 2)) = fun t =>
      α*(3*cos (2*π*(1/3+t))) + β*(-(cos (π*(1/3+t)))^3) + γ := by
    ext1 t
    rw [point,add_assoc (f 0),← add_smul,hg]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,(edge h _).1,(edge h _).2]
  rw [ht] at hv
  have hd := (hasDerivAt_id' (0:ℝ)).const_add (1/3)
  have hy := hv.unique ((((hd.const_mul (2*π)).cos.const_mul 3).const_mul α).add
    ((((hd.const_mul π).cos.pow 3).neg).const_mul β) |>.add_const γ)
  simp only [add_zero,mul_one] at hy
  rw [show π*(1/3) = π/3 by ring1,show 2*π*(1/3) = π-π/3 by ring1,
    sin_pi_sub,sin_pi_div_three,cos_pi_div_three] at hy
  intro hz
  rw [hz] at hy
  apply hn
  apply mul_left_cancel₀ (by positivity : 3*π*√3 ≠ 0)
  linear_combination -8 * hy


variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

theorem rise [DiscreteTopology (even (n := 2) f)] [IsZLattice ℝ (even (n := 2) f)]
    (h : Family (n := 2) r s 0 m f R) (d : Law (even f) R D) :
    NormalRise (even f) D.profile := by
  have a := (weights h).attained
  obtain ⟨B,hB,he,_,hm⟩ := d.first_packet a
  have hf := whole h rfl hB hm
  rw [he] at hf
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨T,M,p⟩ := d.moments a.positive
  obtain ⟨α,β,γ,h₁,h₂⟩ := noncancel (setting h) p (d.nonconstant a) hf
  apply d.first_rise a.lower (h.foot (j := 1) (k := 2) (by decide) (by decide) (by decide))
  exact slope h.toChart (D.layer_smooth _) h₁ h₂
end
end PolarHeat.ClassicalType.Band
