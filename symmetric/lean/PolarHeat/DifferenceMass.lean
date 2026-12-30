/-
The complete mass identity on a reduced difference-root system.
-/
import PolarHeat.ConsecutiveDifferences

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Equiaxial
variable (h : Equiaxial ρ t p)
include h

theorem generated (f : Frame R q) (he : ∀ a ∈ base R q, ∃ i j, i ≠ j ∧ a = p i - p j)
    (hd : ∀ a ∈ base R q, (2:ℝ) • a ∉ roots R) (hx : x ∈ roots R) :
    ∃ i j, i ≠ j ∧ x = p i-p j := by
  refine f.orbit he (fun _ ha h2 => (hd _ ha h2).elim) ?_ ?_ hx
  · rintro _ ⟨i,j,hn,rfl⟩
    exact ⟨_,_,hn.symm,neg_sub ..⟩
  rintro a ha _ _ ⟨i,j,hn,rfl⟩
  obtain ⟨k,l,he,rfl⟩ := he _ ha
  exact ⟨_,_,(Equiv.swap k l).injective.ne hn,by rw [map_sub,h.swap he,h.swap he]⟩

theorem row (hi : ∀ x ∈ roots R, ∃ i j, i ≠ j ∧ x = p i - p j)
    {M : ℝ} (hd : ∀ i j, i ≠ j → mult R (p i-p j) = M)
    {g : V → ℝ} (hg : Function.Even g) (hz : g 0 = 0) :
    mass R g = M/2 * ∑ i, ∑ j, g (p i-p j) := by
  let T := (1/2:ℝ) • ∑ i, ∑ j, sample (p i-p j)
  have ht (u : V → ℝ) : T u = (1/2:ℝ) * ∑ i, ∑ j, u (p i-p j) := by
    simp only [T,LinearMap.smul_apply,LinearMap.sum_apply,sample,LinearMap.proj_apply,smul_eq_mul]
  have he (x) (hx : x ∈ roots R) : T (atom x) = 1 := by
    obtain ⟨i,j,hij,rfl⟩ := hi x hx
    rw [ht,h.counted hij]
    norm_num
  rw [rows _ he hg,ht,show M/2 = 1/2*M by ring,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e,hz]
  rw [hd _ _ e]

end Equiaxial

end
end PolarHeat.Dynkin
