/-
Fundamental Fourier sums equal the elementary symmetric polynomials in the phases.
-/
import PolarHeat.SimplexOrbits
import PolarHeat.WeightCharacter

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

def phase (r : ℝ) (e : Fin n → V) (x : V) (i : Fin n) :=
  Complex.exp ((2 * π * atIndex r e x i : ℝ) * Complex.I)

def elementary (r : ℝ) (e : Fin n → V) (d : ℕ) (x : V) : ℂ :=
  ∑ s ∈ powersetCard d (univ : Finset (Fin n)), ∏ i ∈ s, phase r e x i

lemma exponential_omega (s : Finset (Fin n)) (x : V) :
    exponential (omega r e s) x = ∏ i ∈ s, phase r e x i := by
  have ht : ⟪omega r e s,x⟫ = ∑ i ∈ s, atIndex r e x i := by
    simp [omega,vertex,rescale,atIndex,real_inner_smul_left,sum_inner,mul_sum]
  simp only [exponential,ht,phase,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

lemma elementary_real (d : ℕ) (x : V) :
    (elementary r e d x).re =
      ∑ s ∈ powersetCard d (univ : Finset (Fin n)), Harmonic.wave (omega r e s) x := by
  simp only [elementary,← exponential_omega,Complex.re_sum,exponential,
    Complex.exp_ofReal_mul_I_re,Harmonic.wave]

lemma elementary_one (x : V) :
    elementary r e 1 x = ∑ i, exponential (rescale r (e i)) x := by
  symm
  refine sum_bij (fun i _ => {i}) (by simp) (by simp) ?_ ?_
  · intro s hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
    exact ⟨i,mem_univ _,rfl⟩
  intro i _
  rw [← exponential_omega]
  simp [omega,vertex]

end
end PolarHeat.TypeA
