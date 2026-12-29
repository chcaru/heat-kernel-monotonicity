/-
Relate an even packet to a single orbit, whether or not the orbit contains its negatives.
-/
import PolarHeat.ExtremeDual

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic


open Classical in
def presence (B : List V) (v : V) : ℝ := if v ∈ B then 1 else 0

def paired (B : List V) (v : V) := presence B v + presence B (-v)

omit [InnerProductSpace ℝ V] in
lemma paired_even (U : List V) : Function.Even (paired U) := by
  intro v;rw [paired,paired,neg_neg,add_comm]

variable {U : List V} {A : Packet V} {g : V → ℝ}

omit [InnerProductSpace ℝ V] in
lemma sum_present (hn : U.Nodup) (hc : ∀ v ∈ U,A.c v = r) (hr : 0 < r)
    (g : V → ℝ) :
    A.weight (fun v => presence U v * g v) = r*(U.map g).sum := by
  classical
  have hu : U.toFinset ⊆ A.S := by
    intro v hv;rw [A.mem,hc v (List.mem_toFinset.mp hv)];exact hr.ne'
  rw [← List.sum_toFinset g hn,Packet.weight,← sum_subset hu,mul_sum]
  · refine sum_congr rfl fun v hv => ?_
    have he := List.mem_toFinset.mp hv
    rw [hc _ he,presence,if_pos he,one_mul]
  intro v _ hv
  rw [presence,if_neg (mt List.mem_toFinset.mpr hv),zero_mul,mul_zero]

omit [InnerProductSpace ℝ V] in
lemma negate (A : Packet V) (g : V → ℝ) :
    A.weight (fun v => g (-v)) = A.weight g := by
  refine sum_bij' (fun v _ => -v) (fun v _ => -v) (fun v hv => A.mem_neg.mpr hv)
    (fun v hv => A.mem_neg.mpr hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v)
    (fun v _ => ?_)
  rw [A.even]

omit [InnerProductSpace ℝ V] in
lemma nonzero_weight (hg : Function.Even g) (h₀ : g 0 = 0)
    (hn : U.Nodup) (hc : ∀ v ∈ U,A.c v = r) (hr : 0 < r)
    (hk : ∀ v ∈ A.S,v ≠ 0 → paired U v = m)
    (hs : (U.map g).sum ≠ 0) : A.weight g ≠ 0 := by
  have he : A.weight (fun v => paired U v * g v) = m*A.weight g := by
    rw [← A.scale]
    refine A.weight_congr fun v hv => ?_
    by_cases hz : v = 0
    · simp [hz,h₀]
    rw [hk _ hv hz]
  have ht := negate A (fun v => presence U v * g v)
  have hu : A.weight (fun v => presence U (-v) * g v) =
      A.weight (fun v => presence U v * g v) :=
    (A.weight_congr (fun v _ => congrArg (presence U (-v) * ·) (hg v).symm)).trans ht
  simp only [paired,add_mul] at he
  rw [A.augment,hu,sum_present hn hc hr] at he
  intro hh
  rw [hh,mul_zero,← two_mul] at he
  exact mul_ne_zero two_ne_zero (mul_ne_zero hr.ne' hs) he

lemma slope_moment (U : List V) (x y : V) :
    (U.map (waveSlope x y)).sum = -(2*π) * moment U x y := by
  induction U with
  | nil => simp [moment]
  | cons z U ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [waveSlope,moment,List.map_cons,List.sum_cons]
    ring
end
end PolarHeat.Exceptional
