/-
Exactly thirteen radial zeros in the shortest-logarithm cell. Turns are angles divided by two pi.
-/
import ClassicalGroups.Thirteen

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open MatrixHeat

variable {u : Vec 3}

theorem from_zero (hu : u ∈ zeros) :
    ∃ x y : ℝ, ∃ p : Perm3, u ∘ p = triple x y ∧ vertex x |y| := by
  obtain ⟨p,h⟩ := (list u).mp hu
  rcases h with h|h|h|h
  · exact ⟨0,0,p,h,.inl ⟨rfl,abs_zero⟩⟩
  · exact ⟨π,0,p,h,.inr (.inl ⟨rfl,abs_zero⟩)⟩
  · exact ⟨π,π/3,p,h,.inr (.inr ⟨rfl,abs_of_pos (by positivity)⟩)⟩
  · exact ⟨π,-(π/3),p,h,.inr (.inr ⟨rfl,by rw [abs_neg,abs_of_pos (by positivity)]⟩)⟩

theorem to_zero (p : Perm3) (hp : u ∘ p = triple x y) (hv : vertex x |y|) :
    u ∈ zeros := by
  apply (list u).mpr
  refine ⟨p,?_⟩
  rw [hp]
  rcases hv with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · rw [abs_eq_zero.mp h]; exact .inl rfl
  · rw [abs_eq_zero.mp h]; exact .inr (.inl rfl)
  rcases le_total 0 y with h1|h1
  · rw [abs_of_nonneg h1] at h
    rw [h]; exact .inr (.inr (.inl rfl))
  rw [abs_of_nonpos h1] at h
  rw [show y = -(π/3) by linarith]; exact .inr (.inr (.inr rfl))

theorem admissible (hu : u ∈ zeros) : (∑ i, u i) = 0 ∧ Width u := by
  obtain ⟨x,y,p,he,hv⟩ := from_zero hu
  have hc : 3*|y| ≤ x ∧ x ≤ π := by
    rcases hv with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> constructor <;> linarith [pi_pos]
  constructor
  · rw [← Equiv.sum_comp p u]
    change ∑ i, (u ∘ p) i = 0
    rw [he,triple_zero]
  refine ⟨y/(2*π),?_⟩
  intro i
  obtain ⟨j,rfl⟩ := p.surjective i
  rw [← Function.comp_apply (f := u),he]
  obtain ⟨h1,h2⟩ := abs_le.mp (show |y| ≤ x/3 by linarith [hc.1])
  fin_cases j <;> simp [triple] <;> constructor <;> field_simp <;> linarith [hc.2]

def profile (t : ℝ) (u : Vec 3) (hu : ∑ i, u i = 0) (r : ℝ) :=
  density t (MatrixHeat.diag (r • u) (sum_smul_zero hu r))

theorem profile_derivative (ht : 0 < t) (hu : ∑ i, u i = 0) (p : Perm3)
    (he : u ∘ p = triple x y) :
    deriv (profile t u hu) 1 = x * dx heat t x |y| + |y| * dy heat t x |y| := by
  have h : profile t u hu = fun r => heat t (r*x) (r*y) := by
    funext r
    rw [profile,← diag_perm (by decide) ht (sum_smul_zero hu r) p]
    have hv : (r • u) ∘ p = triple (r*x) (r*y) := by
      rw [triple_linear,← he]; rfl
    simp only [heat,kernel,Reduction.group,MatrixHeat.diag,hv]
  rw [h,(radial ht x y).deriv]

theorem radial_zeros (ht : 0 < t) (u : Vec 3) :
    (Width u ∧ ∃ hu : ∑ i, u i = 0, deriv (profile t u hu) 1 = 0) ↔ u ∈ zeros := by
  constructor
  · rintro ⟨hw,hu,hz⟩
    obtain ⟨x,y,p,he,hc⟩ := sorted hu hw
    rw [profile_derivative ht hu p he,zero_iff ht hc] at hz
    exact to_zero p he hz
  intro hz
  obtain ⟨hu,hw⟩ := admissible hz
  obtain ⟨x,y,p,he,hv⟩ := from_zero hz
  refine ⟨hw,hu,?_⟩
  rw [profile_derivative ht hu p he,(vertex_zero ht hv).1,(vertex_zero ht hv).2,
    mul_zero,mul_zero,zero_add]
end
end HeatKernel.FirstFoot.Triangle
