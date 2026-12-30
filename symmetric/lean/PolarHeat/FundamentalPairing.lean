/-
Sharp fundamental pairings and the characterization of equality at opposite ends.
-/
import PolarHeat.FundamentalCost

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
namespace Frame
variable (h : Frame r e)
include h

lemma omega_dot (s : Finset (Fin n)) (x : V) :
    r * ⟪omega r e s,x⟫ = ∑ i ∈ s, projection e x i := by
  rw [omega,rescale,real_inner_smul_left,mul_inv_cancel_left₀ h.pos.ne',vertex,sum_inner]
  rfl

theorem nested {t : Finset (Fin n)} (ht : s ⊆ t) :
    r * ⟪omega r e s,omega r e t⟫ = s.card * ((n:ℝ) - t.card) / n := by
  rw [h.omega_dot,sum_congr rfl (g := fun _ => 1-t.card/(n:ℝ))
    (fun i hi => by rw [h.omega_coord,if_pos (ht hi)]),sum_const,nsmul_eq_mul]
  have := h.size
  field_simp

lemma cardinal_bound {t : Finset (Fin n)} (ht : s ⊆ t) (hp : 0 < s.card) (hn : t.card < n) :
    1/(n:ℝ) ≤ r * ⟪omega r e s,omega r e t⟫ ∧
      (r * ⟪omega r e s,omega r e t⟫ = 1/(n:ℝ) ↔ s.card = 1 ∧ t.card+1 = n) := by
  have ha : (1:ℝ) ≤ s.card := by exact_mod_cast hp
  have hb : (t.card:ℝ)+1 ≤ n := by exact_mod_cast hn
  rw [h.nested ht,div_le_div_iff_of_pos_right h.size,div_left_inj' h.size.ne']
  refine ⟨by nlinarith,?_⟩
  constructor
  · intro he
    have hc : (s.card:ℝ) = 1 := by nlinarith
    rw [hc,one_mul] at he
    have hd : (t.card:ℝ)+1 = n := by linarith
    exact ⟨by exact_mod_cast hc,by exact_mod_cast hd⟩
  rintro ⟨h₁,h₂⟩
  have hc : (t.card:ℝ)+1 = n := by exact_mod_cast h₂
  rw [h₁,Nat.cast_one,one_mul,← hc]
  ring

lemma omega_ne (hp : 0 < s.card) (hn : s.card < n) : omega r e s ≠ 0 := by
  intro hz
  have ht := (h.cardinal_bound (Subset.refl s) hp hn).1
  rw [hz,inner_zero_left,mul_zero] at ht
  exact (one_div_pos.mpr h.size).not_ge ht

end Frame
end
end PolarHeat.TypeA
