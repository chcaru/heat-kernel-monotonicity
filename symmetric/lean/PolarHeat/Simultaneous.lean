/-
Identification of the simultaneous-antipode period lattice as the rotated square.
-/
import PolarHeat.PairCoordinates

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι]

def diagonal (R : ι → Factor V) (i j : ι) :=
  Submodule.span ℤ ({axis R i + axis R j,axis R i - axis R j} : Set V)

namespace Lock

variable (h : Lock R L i j) (p : Periods R L Q)
include h p

lemma second : axis R i - axis R j ∈ L := by
  have he := L.sub_mem h.flip (p.sub (p.coroot j))
  rw [two_smul] at he
  convert! he using 1
  abel

lemma square :
    ⟪axis R i + axis R j,axis R i - axis R j⟫ = 0 ∧
    ‖axis R i + axis R j‖ = ‖axis R i - axis R j‖ := by
  rw [inner_sub_right,inner_add_left,inner_add_left,h.inner,
    inner_eq_zero_symm.mp h.inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.size p,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,norm_sub_sq_real,h.inner]
  constructor <;> ring

lemma parity {m n : ℤ} (hz : m • axis R i + n • axis R j ∈ L) :
    ∃ r : ℤ, n-m = 2*r := by
  have he : (2:ℤ) • axis R j ∈ L := by simpa only [two_smul] using p.sub (p.coroot j)
  apply period_even he h.other
  have hl := L.sub_mem hz (L.smul_mem m h.flip)
  rwa [smul_add,add_sub_add_left_eq_sub,← sub_smul] at hl

theorem lattice (hp : Paired R L) :
    within L (sector R L i) = diagonal R i j := by
  rw [sector_pair hp h]
  apply le_antisymm
  · intro y hy
    have he := h.parts p (z := y) hy.2
    obtain ⟨a,ha⟩ := p.integral_part i hy.1
    obtain ⟨b,hb⟩ := p.integral_part j hy.1
    rw [ha,hb] at he
    have hL : y ∈ L := hy.1
    rw [he] at hL ⊢
    obtain ⟨r,hr⟩ := h.parity p hL
    have h₁ : axis R i + axis R j ∈ diagonal R i j := Submodule.subset_span (by simp)
    have h₂ : axis R i - axis R j ∈ diagonal R i j := Submodule.subset_span (by simp)
    convert! (diagonal R i j).sub_mem ((diagonal R i j).smul_mem (a+r) h₁)
      ((diagonal R i j).smul_mem r h₂) using 1
    rw [show b = a + 2*r by omega]
    module
  apply Submodule.span_le.mpr
  have h₁ : axis R i ∈ block R i ⊔ block R j :=
    Submodule.mem_sup_left ((block R i).smul_mem _ (linked.refl R i).mem)
  have h₂ : axis R j ∈ block R i ⊔ block R j :=
    Submodule.mem_sup_right ((block R j).smul_mem _ (linked.refl R j).mem)
  rintro y (rfl|rfl)
  · exact ⟨h.flip,Submodule.add_mem _ h₁ h₂⟩
  exact ⟨h.second p,Submodule.sub_mem _ h₁ h₂⟩

end Lock
end
end PolarHeat.Deck
