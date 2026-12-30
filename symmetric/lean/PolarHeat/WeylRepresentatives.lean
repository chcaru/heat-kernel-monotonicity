/-
The orbit maximum in a regular direction gives the dominant representative.
-/
import PolarHeat.DominantUnique
import PolarHeat.FiniteWeyl

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

def orbit (R : ι → Factor V) (u : V) := Set.range (fun g : group R => g.val u)

lemma orbit_self (R : ι → Factor V) (u : V) : u ∈ orbit R u := ⟨1,rfl⟩

lemma orbit_step (g : group R) (hx : x ∈ orbit R u) : g.val x ∈ orbit R u := by
  obtain ⟨h,rfl⟩ := hx
  exact ⟨g*h,rfl⟩

lemma orbit_rev (hx : x ∈ orbit R u) : u ∈ orbit R x := by
  obtain ⟨h,rfl⟩ := hx
  exact ⟨h⁻¹,h.val.symm_apply_apply _⟩

lemma orbit_trans (hx : x ∈ orbit R u) (hy : y ∈ orbit R x) : y ∈ orbit R u := by
  obtain ⟨g,rfl⟩ := hy
  exact orbit_step g hx

lemma orbit_eq (hx : x ∈ orbit R u) : orbit R x = orbit R u :=
  Set.Subset.antisymm (fun _ => orbit_trans hx) (fun _ => orbit_trans (orbit_rev hx))

lemma orbit_integral (p : CentralForm R L) (hu : integerOn L u) (hx : x ∈ orbit R u) :
    integerOn L x := by
  obtain ⟨g,rfl⟩ := hx
  exact group.integral g p hu

variable [Fintype ι]
lemma orbit_energy (w : Weyl R) (hx : x ∈ orbit R u) : energy R x = energy R u := by
  obtain ⟨g,rfl⟩ := hx
  exact group.preserves g w u

theorem dominant_rep [Finite (group R)] (f : Oriented R q) (u : V) :
    ∃ x ∈ orbit R u, Dominant R q x := by
  obtain ⟨x,hx,hm⟩ := (Set.finite_range (fun g : group R => g.val u)).isCompact.exists_isMaxOn
    (show (orbit R u).Nonempty from ⟨u,orbit_self R u⟩)
    (f := fun v => ⟪v,q⟫) (by fun_prop)
  refine ⟨x,hx,fun a ha => ?_⟩
  have he : ⟪reflect a x,q⟫ ≤ ⟪x,q⟫ := hm (orbit_step ⟨_,group.root_mem ha.1⟩ hx)
  rw [reflect_eq,inner_sub_left,real_inner_smul_left] at he
  have ht := nonneg_of_mul_nonneg_left (show 0 ≤ height a x * ⟪a,q⟫ by linarith) ha.2
  rw [height_eq] at ht
  rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr (f.ne ha.1)) 2)] at ht
  linarith

end
end PolarHeat.Harmonic
