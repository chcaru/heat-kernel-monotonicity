/-
The optimal allowed single indices and all ties between them.
-/
import PolarHeat.CyclicHighest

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

def SmallDegree (n d : ℕ) := d = 1 ∨ d = 2 ∨ d = 3 ∧ n = 6

def LargeDegree (n d : ℕ) := d = 3 ∧ 9 ≤ n ∨ 4 ≤ d

lemma degree_cases (hn : 4 ≤ n) (hd : d ∣ n) : SmallDegree n d ∨ LargeDegree n d := by
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  by_cases he : d = 3
  · subst d
    obtain ⟨c,rfl⟩ := hd
    unfold SmallDegree LargeDegree
    omega
  unfold SmallDegree LargeDegree
  omega

lemma edge_range (ha : 0 < a) (hn : a < n) (hd : d ∣ n) (hc : d ∣ a) :
    d ≤ a ∧ a + d ≤ n := by
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) (Nat.dvd_sub hd hc)
  exact ⟨Nat.le_of_dvd ha hc,by omega⟩

lemma best_single (hr : 0 < r) (hm : 0 ≤ m) (ha : 0 < a) (hn : a < n)
    (hd : d ∣ n) (hc : d ∣ a) :
    single n r m d ≤ single n r m a ∧
      (single n r m a = single n r m d ↔ a = d ∨ a + d = n) := by
  obtain ⟨hl,hu⟩ := edge_range ha hn hd hc
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < 1/(n:ℝ)+m/2 := by positivity
  have he : (a:ℝ)*(n-a) - d*(n-d:ℝ) = (a-d:ℝ)*(n-(a+d):ℝ) := by ring
  have h₁ : (d:ℝ) ≤ a := by exact_mod_cast hl
  have h₂ : (a:ℝ)+d ≤ n := by exact_mod_cast hu
  unfold single
  rw [div_le_div_iff_of_pos_right hr,mul_le_mul_iff_left₀ hh,
    div_left_inj' hr.ne',mul_left_inj' hh.ne',← sub_eq_zero,he,mul_eq_zero,
    sub_eq_zero,sub_eq_zero,eq_comm (a := (n:ℝ))]
  exact ⟨by nlinarith,by norm_cast⟩

end
end PolarHeat.TypeA
