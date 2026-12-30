/-
Identification of the mixed orbit sum with the polynomial T in the individual cosines.
-/
import PolarHeat.MixedSupport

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

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

def cosine (r : ℝ) (f : Fin (n+1) → V) (x : V) (i) := cos (2*π*entry r f x i)

def mixedSum (r : ℝ) (f : Fin (n+1) → V) (x : V) :=
  ∑ i, ∑ j, if i < j then cosine r f x i * cosine r f x j else 0

lemma two_waves (i j : Fin (n+1)) :
    ∑ b : Bool, Harmonic.wave (frequency r f (i,j,b)) x =
      2*(cosine r f x i * cosine r f x j) := by
  simp only [Fintype.sum_bool,frequency,Bool.false_eq_true,ite_true,ite_false,plus,minus,
    Harmonic.wave,inner_add_left,inner_sub_left,mul_add,mul_sub,cos_add,cos_sub,cosine,entry]
  ring

lemma wave_sum (x : V) : ∑ u ∈ labels n, Harmonic.wave (frequency r f u) x =
    2 * mixedSum r f x := by
  rw [labels,sum_filter,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,mixedSum,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i < j
  · simp only [if_pos e,two_waves]
  simp [e]

lemma Paired.frequency_equal (hp : Paired f A) (hn : 2 ≤ n) (u) (hu : u ∈ labels n)
    (v) (hv : v ∈ labels n) : A.c (frequency r f u) = A.c (frequency r f v) := by
  have h₁ (w) (hw : w ∈ labels n) : A.c (frequency r f w) = A.c (plus r f w.1 w.2.1) := by
    unfold frequency
    split
    · rfl
    exact hp.minus_equal hn (mem_filter.mp hw).2.ne
  rw [h₁ u hu,h₁ v hv]
  exact hp.plus_equal (mem_filter.mp hu).2.ne (mem_filter.mp hv).2.ne

lemma Chart.mixed_packet (h : Chart r f) (hn : 2 ≤ n)
    (ha : activePacket A) (hp : Paired f A) (hs : supportedAway A (Middle f)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * mixedSum r f x := by
  obtain ⟨a,hp,hg⟩ := indexed ha (fun u hu hh => h.mixed (hs _ hu hh))
    (hp.frequency_equal hn) h.labels_inj h.no_negative
  exact ⟨a*2,by positivity,fun x => by rw [hg,wave_sum,mul_assoc a]⟩

end
end PolarHeat.ClassicalType
