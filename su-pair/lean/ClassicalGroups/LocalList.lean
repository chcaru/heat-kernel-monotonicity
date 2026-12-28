/-
A uniform neighborhood, exhaustion by the finite list, and isolation at transition.
-/
import ClassicalGroups.TwoValues

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)} {F : Family n}

theorem Family.scalar_critical (F : Family n) (hx : center z.2 = 0) : F.Critical z := by
  rw [F.centered z,hx]
  intro i
  have he (j : Fin n) : F.G j (z.1,0) = F.G i (z.1,0) := F.G_equal rfl
  have hs := F.sum_G (z.1,0)
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (Fin.pos i).ne')

abbrev ListOf (F : Family n) := ∀ S : Finset (Fin n), Small S → Law F S

def catalog (h : Turning F) : ListOf F := fun _ hs => (law_exists h hs).some

theorem Law.radius (L : Law F S) :
    ∀ᶠ z : E n in 𝓝 0, ∀ r : ℝ, center z.2 = ray S r → |r| ≤ L.δ := by
  obtain ⟨i,j,h⟩ := L.small.cut
  have hg := (gap_smooth i j).continuous.continuousAt (x := 0)
  have hx : gap i j 0 = 0 := by simp [gap]
  have hh := hg.eventually (Ioo_mem_nhds (show -L.δ < gap i j 0 by
    rw [hx];exact neg_neg_of_pos L.pos) (show gap i j 0 < L.δ by rw [hx];exact L.pos))
  filter_upwards [hh] with z hz
  intro r hr
  rw [← ray_gap h r,← hr,center_gap]
  exact (abs_lt.mpr hz).le

theorem Law.local_iff (L : Law F S) : ∀ᶠ z : E n in 𝓝 0,
    ∀ r : ℝ, center z.2 = ray S r → oriented (balanced S) r →
    (F.Critical z ↔ active (balanced S) z.1 ∧ r = L.r z.1) := by
  filter_upwards [L.radius,(continuous_fst.tendsto (0:E n)).eventually L.roots] with z hz hh
  intro r he hor
  rw [block_iff he,← hh r (hz r he),and_iff_right hor]

theorem local_list (h : Turning F) (L : ListOf F) :
    ∀ᶠ z : E n in 𝓝 0, F.Critical z ↔ center z.2 = 0 ∨
      ∃ S : Finset (Fin n), ∃ hs : Small S, active (balanced S) z.1 ∧
        center z.2 = ray S ((L S hs).r z.1) := by
  have hu : ∀ᶠ z : E n in 𝓝 0, ∀ S : Finset (Fin n), ∀ hs : Small S,
      (∀ r : ℝ, center z.2 = ray S r → oriented (balanced S) r →
        (F.Critical z ↔ active (balanced S) z.1 ∧ r = (L S hs).r z.1)) ∧
      (active (balanced S) z.1 → oriented (balanced S) ((L S hs).r z.1) ∧
        F.Critical (atBlock S z.1 ((L S hs).r z.1))) := by
    simp only [Filter.eventually_all]
    intro S hs
    exact (L S hs).local_iff.and ((continuous_fst.tendsto (0:E n)).eventually (L S hs).critical)
  filter_upwards [separated h,hu] with z hz hu
  refine ⟨fun hc => ?_,?_⟩
  · by_cases he : center z.2 = 0
    · exact Or.inl he
    obtain ⟨S,r,hs,hr,hy⟩ := representation hz hc he
    obtain ⟨ha,hr'⟩ := ((hu S hs).1 r hy hr).mp hc
    exact Or.inr ⟨S,hs,ha,hr' ▸ hy⟩
  rintro (he|⟨S,hs,ha,he⟩)
  · exact F.scalar_critical he
  exact (block_iff he).mpr ((hu S hs).2 ha).2


theorem isolated (h : Turning F) :
    ∀ᶠ x : Vec n in 𝓝 0, F.Critical (0,x) ↔ center x = 0 := by
  have he := (show Continuous (fun x : Vec n => ((0:ℝ),x)) by fun_prop).tendsto 0
  filter_upwards [he.eventually (local_list h (catalog h))] with x hx
  simpa [active] using hx

theorem heat_list : ∀ᶠ m : ℕ in atTop, ∃ L : ListOf (chosen m),
    ∀ᶠ z in 𝓝 0, (chosen m).Critical z ↔ center z.2 = 0 ∨
      ∃ S, ∃ hs : Small S, active (balanced S) z.1 ∧ center z.2 = ray S ((L S hs).r z.1) := by
  filter_upwards [selected_turn] with m h
  exact ⟨catalog h,local_list h _⟩
end
end HeatKernel.FirstFoot.Branches
