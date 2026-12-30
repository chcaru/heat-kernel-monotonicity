/-
The proper nontrivial cyclic quotients and the sole equality case for the outside length.
-/
import PolarHeat.CyclicVertices
import PolarHeat.TypeAShort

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

lemma step_bounds (hp : 1 < d) (hl : d < n) (hd : d ∣ n) :
    1 < n / d ∧ n / d + n / d ≤ n := by
  have he := Nat.div_mul_cancel hd
  have hf : 1 < n/d := by
    by_contra! ht
    have := Nat.mul_le_mul_right d ht
    rw [he,one_mul] at this
    omega
  exact ⟨hf,by
    rw [← mul_two]
    exact (Nat.mul_le_mul_left (n/d) (show 2 ≤ d from hp)).trans_eq he⟩

lemma proper_gap (hr : 4 ≤ n) (hp : 1 < d) (hl : d < n) (hd : d ∣ n)
    (he : n = 4 → d ≠ 2) :
    1 < (n/d:ℕ) * ((n:ℝ)-(n/d:ℕ)) / n := by
  obtain ⟨ha,hb⟩ := step_bounds hp hl hd
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn,one_mul]
  by_contra! hs
  have hv : n/d * (n-n/d) ≤ n := by
    exact_mod_cast (show (n/d:ℕ) * (↑(n-n/d):ℝ) ≤ n by
      rwa [Nat.cast_sub (show n/d ≤ n by omega)])
  obtain ⟨hn',_⟩ := sizes hr ha (by omega) hv
  apply he hn'
  subst n
  interval_cases d <;> norm_num at *

end
end PolarHeat.TypeA
