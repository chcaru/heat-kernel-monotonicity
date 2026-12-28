/-
Existence of each involution class, ordering of critical values, and the single minimum orbit.
-/
import ClassicalGroups.Multiplicity

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ} {P Q : M.El}

theorem rotate_history (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    (∑ i, M.x (b.rotate θ) i) = ∑ i, coords θ i := by
  have hh := M.sum_x (b.rotate θ)
  rw [moment_rotate] at hh
  simp only [pS,pow_one,add_left_inj] at hh
  exact hh.symm

theorem realize (k : ℕ) (h : k ≤ M.r) :
    ∃ P : M.El, P * P = 1 ∧ M.multi P = k := by
  let b := M.frame 1 1
  let θ : Coord M.r := fun i => if i.val < k then 0 else π
  have hp : b.rotate θ * b.rotate θ = 1 := by
    rw [rotate_square]
    intro i
    unfold θ
    split <;> simp
  have he : coords θ = vertex M.r k := by
    ext i
    simp only [θ,coords,Function.comp_apply,vertex]
    split <;> simp [point_zero,point_pi]
  refine ⟨b.rotate θ,hp,?_⟩
  have hh := M.rotate_history b θ
  rw [M.count_pos hp,he,ones_eq (vertex_binary _ _),ones_vertex h] at hh
  exact_mod_cast hh

theorem level (ht : 0 < t) (hp : P * P = 1) :
    M.heat t 1 P = M.G.radial t (vertex M.r (M.multi P)) :=
  vertex_value _ ht (M.binary hp)

theorem order (ht : 0 < t) (hp : P * P = 1) (hq : Q * Q = 1) :
    M.heat t 1 P < M.heat t 1 Q ↔ M.multi P < M.multi Q := by
  rw [M.level ht hp,M.level ht hq]
  exact (vertex_order M.G ht).lt_iff_lt (M.multi_le _) (M.multi_le _)

theorem orbit (ht : 0 < t) (hp : P * P = 1) (hq : Q * Q = 1) :
    M.heat t 1 P = M.heat t 1 Q ↔ IsConj P Q := by
  rw [M.level ht hp,M.level ht hq,M.conj_iff hp hq]
  exact (vertex_order M.G ht).injOn.eq_iff (M.multi_le _) (M.multi_le _)

def Minimum (t : ℝ) (P : M.El) : Prop := ∀ Q, M.heat t 1 P ≤ M.heat t 1 Q

theorem minimum_iff (ht : 0 < t) : M.Minimum t P ↔ M.x P = 0 := by
  have hh := M.G.radial_min ht (coords_mem (M.angles 1 P)).1
  constructor
  · intro hm
    have h := hm ((M.frame 1 1).rotate fun _ => π)
    rw [M.heat_axis ht,angular,show coords (fun _ : Fin M.r => π) = 0 from
      funext fun _ => point_pi] at h
    exact hh.2.mp (le_antisymm h hh.1)
  intro h Q
  change M.G.radial t (M.x P) ≤ _
  rw [h]
  exact (M.G.radial_min ht (coords_mem (M.angles 1 Q)).1).1

theorem minimum_orbit (ht : 0 < t) :
    ∃ P : M.El, P * P = 1 ∧ M.multi P = 0 ∧ ∀ Q : M.El, M.Minimum t Q ↔ IsConj P Q := by
  obtain ⟨P,hp,e⟩ := M.realize 0 (Nat.zero_le _)
  have he := M.level ht hp
  rw [e,show vertex M.r 0 = 0 by ext; simp [vertex]] at he
  have hP : M.Minimum t P := fun R => by
    rw [he]; exact (M.G.radial_min ht (coords_mem (M.angles 1 R)).1).1
  refine ⟨P,hp,e,fun Q => ?_⟩
  constructor
  · intro hQ
    have hc : Critical (M.heat t 1) Q := by
      intro γ hγ hd
      have hf := (M.identity_regular ht).lower (show 1 ≤ (2:WithTop ℕ∞) by norm_num)
      have hv := any_curve hγ hd.hasDerivAt
      have hh : IsLocalMin (M.heat t 1 ∘ γ) 0 := .of_forall fun x => by
        simp only [Function.comp_apply,hγ]; exact hQ _
      exact (hv.derivative hf).differentiableAt.hasDerivAt.congr_deriv hh.deriv_eq_zero
    exact (M.orbit ht hp ((M.stationary ht Q).mp hc)).mp (le_antisymm (hP _) (hQ _))
  · intro hc
    have hq : Q * Q = 1 := by
      obtain ⟨g,rfl⟩ := isConj_iff.mp hc
      rw [mul_assoc (g*P),mul_assoc g P g⁻¹,inv_mul_cancel_left,← mul_assoc,
        mul_assoc g P,hp,mul_one,mul_inv_cancel]
    rw [← (M.orbit ht hp hq)] at hc
    exact fun R => hc ▸ hP R
end Model

end Polar
end
end HeatKernel.ClassicalGroups
