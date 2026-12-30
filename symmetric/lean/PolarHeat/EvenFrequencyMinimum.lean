/-
The mixed root is strictly cheapest among nonzero integral frequencies of even sum.
-/
import PolarHeat.EvenFrequency

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

def Middle (f : Fin (n+1) → V) (x : V) :=
  ∃ i j, i ≠ j ∧ magnitude f x = duad i j

def Doubled (f : Fin (n+1) → V) (x : V) :=
  ∃ i, magnitude f x = twice i

def mixedCost (n : ℕ) (r s l m : ℝ) := middlePrice n m (s+2*l) / r
def doubled (n : ℕ) (r s l m : ℝ) := twicePrice n m (s+2*l) / r

namespace Dispersion
variable (h : Dispersion r s l m f R)
include h

lemma cheaper : mixedCost n r s l m < doubled n r s l m := by
  apply (div_lt_div_iff_of_pos_right h.positive).mpr
  unfold middlePrice twicePrice
  linarith [h.middle]

lemma sharp {a : Fin (n+1) → ℝ} (hp : ∀ i, 0 ≤ a i) (ha : a ≤ magnitude f x) :
    price m (s+2*l) a / r ≤ energy R x ∧
      (energy R x = price m (s+2*l) a / r → magnitude f x = a) := by
  have hs := h.short
  have hl := h.long
  obtain ⟨he,hf⟩ := price_mono h.middle (show 0 ≤ s+2*l by positivity) hp ha
  rw [← h.formula] at he hf
  rw [div_le_iff₀ h.positive,eq_div_iff h.positive.ne',mul_comm (energy R x)]
  exact ⟨he,fun e => (hf e.symm).symm⟩

lemma mid_bound (hx : integerOn (half f) x) (hn : x ≠ 0) :
    mixedCost n r s l m ≤ energy R x ∧ (energy R x = mixedCost n r s l m ↔ Middle f x) := by
  have eqn (i j) (he : i ≠ j) (hf : magnitude f x = duad i j) :
      energy R x = mixedCost n r s l m := by
    rw [mixedCost,eq_div_iff h.positive.ne',mul_comm,h.formula,hf,price_duad he]
  refine ⟨?_,?_,by rintro ⟨i,j,he,hf⟩;exact eqn i j he hf⟩
  · rcases h.either hx hn with ⟨i,j,ij,ht⟩|⟨i,ht⟩
    · have hb := (h.sharp (fun k => by rcases duad_binary ij k with e|e <;> norm_num [e]) ht).1
      rwa [price_duad ij] at hb
    have hb := (h.sharp (fun k => by simp [twice,unit];split <;> norm_num) ht).1
    rw [price_twice] at hb
    exact h.cheaper.le.trans hb
  intro he
  rcases h.either hx hn with ⟨i,j,ij,ht⟩|⟨i,ht⟩
  · have hb := (h.sharp (fun k => by rcases duad_binary ij k with e|e <;> norm_num [e]) ht).2
    rw [price_duad ij] at hb
    exact ⟨i,j,ij,hb he⟩
  have hb := (h.sharp (fun k => by simp [twice,unit];split <;> norm_num) ht).1
  rw [price_twice,he] at hb
  exact (h.cheaper.not_ge hb).elim

end Dispersion

end
end PolarHeat.ClassicalType
