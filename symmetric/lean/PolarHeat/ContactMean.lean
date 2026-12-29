/-
Average all minimizing displacements on a lattice face. An integral affine reflection through the contact point kills the normal component.
-/
import PolarHeat.DominantOutside
import PolarHeat.FootRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}


variable [FiniteDimensional ℝ V] [DiscreteTopology Q]

def contacts (Q : Submodule ℤ V) [DiscreteTopology Q] (q : V) : Finset V :=
  (show {z | Nearest Q q z}.Finite from
    (finite_period_ball Q q ‖q‖).subset fun z hz => ⟨by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
      simpa using hz.2 0 Q.zero_mem,hz.1⟩).toFinset

lemma mem_contacts : z ∈ contacts Q q ↔ Nearest Q q z := Set.Finite.mem_toFinset ..

def total (Q : Submodule ℤ V) [DiscreteTopology Q] (q : V) :=
  ∑ z ∈ contacts Q q, (q-z)

def flip (r : ℝ) (x q z : V) := z + (⟪x,q-z⟫/r) • x

omit [FiniteDimensional ℝ V] [DiscreteTopology Q] in
lemma flip_displacement (r : ℝ) (x q z : V) :
    q-flip r x q z = (q-z) - (⟪x,q-z⟫/r) • x := by rw [flip,sub_add_eq_sub_sub]

omit [FiniteDimensional ℝ V] [DiscreteTopology Q] in
lemma flip_normal (hr : 0 < r) (hx : ‖x‖^2 = 2*r) (q z : V) :
    ⟪x,q-flip r x q z⟫ = -⟪x,q-z⟫ := by
  rw [flip_displacement,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
  field_simp
  ring

lemma total_normal (hr : 0 < r) (hx : ‖x‖^2 = 2*r) (hq : x ∈ Q)
    (hi : ∀ z ∈ Q, ∃ b : ℤ, ⟪x,q-z⟫ = b*r) : ⟪x,total Q q⟫ = 0 := by
  have hf (z) (hz : z ∈ contacts Q q) : flip r x q z ∈ contacts Q q := by
    rw [mem_contacts] at hz ⊢
    obtain ⟨b,hb⟩ := hi _ hz.1
    refine ⟨Q.add_mem hz.1 ?_,fun y hy => le_trans ?_ (hz.2 _ hy)⟩
    · rw [hb,mul_div_cancel_right₀ _ hr.ne',Int.cast_smul_eq_zsmul ℝ]
      exact Q.smul_mem b hq
    rw [flip_displacement,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hx,real_inner_smul_right,real_inner_comm x]
    field_simp
    exact le_of_eq (by ring)
  rw [total,inner_sum]
  apply sum_involution (fun z _ => flip r x q z)
  · intro z _
    rw [flip_normal hr hx,add_neg_cancel]
  · intro z _ hn he
    have hh := flip_normal hr hx q z
    rw [he] at hh
    exact hn (by linarith)
  · exact hf
  intro z _
  rw [flip,flip_normal hr hx,neg_div,neg_smul,flip]
  abel
end
end PolarHeat.Exceptional
