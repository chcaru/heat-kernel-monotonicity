/-
The full highest-root wave is the squared first elementary norm minus n.
-/
import PolarHeat.ElementaryWaves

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

def ordered (n : ℕ) := ((univ : Finset (Fin n)) ×ˢ univ).filter
  (fun p : Fin n × Fin n => p.1 ≠ p.2)

@[simp] lemma in_ordered {p : Fin n × Fin n} : p ∈ ordered n ↔ p.1 ≠ p.2 := by
  simp [ordered]

lemma highest_wave (r : ℝ) (e : Fin n → V) (x : V) :
    ∑ p ∈ ordered n, exponential (root r e p.1 p.2) x =
      ((‖elementary r e 1 x‖ ^ 2 : ℝ) : ℂ) - n := by
  let P := (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))
  let f := fun p : Fin n × Fin n => exponential (root r e p.1 p.2) x
  have ht : ∑ p ∈ P, f p = ((‖elementary r e 1 x‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [P]
    rw [elementary_one,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_product,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f,root,rescale,smul_sub,exponential_sub]
    rfl
  have hd : ∑ p ∈ P with ¬ p.1 ≠ p.2, f p = (n:ℂ) := by
    dsimp only [P]
    rw [sum_filter,sum_product]
    simp [f,root,rescale,exponential]
  apply eq_sub_iff_add_eq.mpr
  rw [← hd,← ht]
  exact sum_filter_add_sum_filter_not P _ f

lemma highest_cos (r : ℝ) (e : Fin n → V) (x : V) :
    ∑ p ∈ ordered n, Harmonic.wave (root r e p.1 p.2) x = ‖elementary r e 1 x‖ ^ 2 - n := by
  simpa only [exponential,Complex.re_sum,Harmonic.wave,Complex.sub_re,
    Complex.ofReal_re,Complex.natCast_re,Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (highest_wave r e x)

end
end PolarHeat.TypeA
