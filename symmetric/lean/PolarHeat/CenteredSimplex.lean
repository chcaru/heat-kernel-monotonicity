/-
Centering the path recovers the trace-zero Gram matrix in all ranks.
-/
import PolarHeat.ChainSums

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

variable {m : ℕ} {p : Fin m → V}

def center (p : Fin m → V) := (m:ℝ)⁻¹ • ∑ i, p i

def centered (p : Fin m → V) (i) := p i - center p

structure Simplex (ρ : ℝ) (p : Fin m → V) : Prop where
  pos : 0 < ρ
  gram : ∀ i j, ⟪p i,p j⟫ = ρ * (delta i j - 1/m)

theorem center_pair [NeZero m] {z : Fin m}
    (hp : ∀ i j, ⟪p i,p j⟫ = ρ * (delta i j - delta z j - delta i z + 1)) (i) :
    ⟪p i,center p⟫ = ρ * (1-delta i z) := by
  rw [center,real_inner_smul_right,inner_sum]
  simp only [hp,← mul_sum,sum_add_distrib,sum_sub_distrib]
  simp only [delta,sum_ite_eq,Finset.mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  ring

theorem make_simplex [NeZero m] {z : Fin m} (hρ : 0 < ρ)
    (hp : ∀ i j, ⟪p i,p j⟫ = ρ * (delta i j - delta z j - delta i z + 1)) :
    Simplex ρ (centered p) := by
  have ht : ⟪center p,center p⟫ = ρ * (1 - 1/(m:ℝ)) := by
    conv_lhs => lhs;rw [center]
    rw [real_inner_smul_left,sum_inner]
    simp only [center_pair hp,← mul_sum,sum_sub_distrib,delta,sum_ite_eq',Finset.mem_univ,
      if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  refine ⟨hρ,?_⟩
  intro i j
  rw [centered,centered,inner_sub_left,inner_sub_right,inner_sub_right,hp,
    real_inner_comm (p j) (center p),center_pair hp,center_pair hp,ht,delta_sym z j]
  ring

namespace Plain
variable (h : Plain R q n v) (f : Frame R q) (he : ‖v 0‖^2 = 2*ρ)
include h f he

theorem centered_gram : Simplex ρ (centered (fun i : Fin (n+2) => partials v i.val)) := by
  have hp := pow_pos (norm_pos_iff.mpr (f.ne (h.vertex 0 (by omega)).1.1)) 2
  apply make_simplex (z := 0) (by linarith)
  intro i j
  rw [h.point_pair f he (by omega) (by omega)]
  have hd (a b : Fin (n+2)) : delta a.val b.val = delta a b := by simp only [delta,Fin.val_inj]
  rw [hd i j,show delta 0 j.val = delta (0 : Fin (n+2)) j from hd 0 j,
    show delta i.val 0 = delta i (0 : Fin (n+2)) from hd i 0]

end Plain

end
end PolarHeat.Dynkin
