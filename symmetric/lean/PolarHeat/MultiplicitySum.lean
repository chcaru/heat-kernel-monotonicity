/-
Evaluate the mass functional by a linear test counting each active root once up to sign.
-/
import PolarHeat.EdgeMultiplicities

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

omit [InnerProductSpace ℝ V] in
theorem atom_neg (x : V) : atom (-x) = atom x := by
  funext y
  unfold atom
  rw [neg_eq_iff_eq_neg,neg_inj]
  split_ifs <;> tauto

omit [InnerProductSpace ℝ V] in
theorem atom_comm (x y : V) : atom x y = atom y x := by
  unfold atom
  have he : (x = y ∨ x = -y) ↔ (y = x ∨ y = -x) :=
    or_congr eq_comm (by rw [eq_comm,neg_eq_iff_eq_neg])
  split_ifs <;> tauto

omit [InnerProductSpace ℝ V] in
theorem atoms (R : ι → Factor V) {g : V → ℝ} (hg : Function.Even g) :
    (fun x => mult R x * g x) = ∑ i, ((R i).m * g (R i).a) • atom (R i).a := by
  funext x
  rw [mult,mass,sum_mul,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,atom_comm (R i).a]
  by_cases e : x = (R i).a ∨ x = -(R i).a
  · rcases e with rfl|rfl <;> simp [atom,hg _]
  simp [atom,e]

omit [InnerProductSpace ℝ V] in
theorem rows (T : (V → ℝ) →ₗ[ℝ] ℝ) (ht : ∀ x ∈ roots R, T (atom x) = 1)
    {g : V → ℝ} (hg : Function.Even g) : mass R g = T (fun x => mult R x * g x) := by
  rw [atoms R hg,map_sum,mass]
  apply sum_congr rfl
  intro i _
  rw [map_smul,ht _ ⟨i,Or.inl rfl⟩,smul_eq_mul,mul_one]

theorem System.nonneg (h : System R) (x : V) : 0 ≤ mult R x := by
  by_cases e : x ∈ roots R
  · exact (h.active.mpr e).le
  exact (Arrangement.zero e).ge

end
end PolarHeat.Dynkin
