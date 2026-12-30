/-
The extra bisectors are strictly inactive along the tested edge near the distinguished point.
-/
import PolarHeat.CyclicTrack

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

lemma room (hn : 4 ≤ n) :
    0 < n * middlePoint n - 1 ∧ n * middlePoint n - 1 < 1 ∧ middlePoint n < 3/(2*n) := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have ha : 0 < (n:ℝ) := by linarith
  unfold middlePoint
  constructor
  · field_simp
    linarith
  constructor <;> field_simp <;> linarith

lemma ceiling (hp : 0 < a) (hn : a < n) (hd : d ∣ n)
    (hs : 3*d ≤ n) (hm : n / d ∣ a) : a + 3 ≤ n := by
  have hu := Nat.pos_of_dvd_of_pos hd (by omega)
  have he := (Nat.le_div_iff_mul_le hu).mpr hs
  have hb := (edge_range hp hn (Nat.div_dvd_of_dvd hd) hm).2
  omega

lemma strict_top {f : Fin n → ℝ} {u : ℝ} (hu : u < 3/(2*n)) (hf : ∀ i, f i ≤ u)
    (hp : 0 < s.card) (hn : s.card + 3 ≤ n) :
    (∑ i ∈ s, f i) < (s.card:ℝ)*(n-s.card)/(2*n) := by
  refine (sum_le_sum (s := s) (fun i _ => hf i)).trans_lt ?_
  rw [sum_const,nsmul_eq_mul]
  have he : (s.card:ℝ)+3 ≤ n := by exact_mod_cast hn
  have hh : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ)<s.card)).trans_le
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end PolarHeat.TypeA
