/-
The facet reflections act by signed permutations, on both vectors and covectors.
-/
import PolarHeat.CubeFrame

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {n : ℕ} {f : Fin (n+1) → V} {x : V} {r : ℝ} {w : Mirror V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def SignedAxes (f : Fin (n+1) → V) (T : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ p : Equiv.Perm (Fin (n+1)), ∀ i, T (f i) = f (p i) ∨ T (f i) = -f (p i)

lemma mirror_neg {c : ℝ} (hc : c ≠ 0) (e : w.n = c • x) : w.linear x = -x := by
  exact mirror_swap (c := c/2) (by positivity)
    (by rw [e]; module) (by rw [norm_neg])

lemma Square.signed (h : Square f r) (hw : w ∈ panels f) : SignedAxes f w.linear := by
  rcases panels_normal _ hw with ⟨i,e⟩|⟨i,j,hij,e⟩
  · obtain ⟨c,hc,he⟩ : ∃ c : ℝ, c ≠ 0 ∧ w.n = c • f i := by
      rcases e with e|e
      · exact ⟨1,one_ne_zero,by rw [e,one_smul]⟩
      exact ⟨-1,by norm_num,by simp [e]⟩
    refine ⟨Equiv.refl _,fun k => ?_⟩
    by_cases ek : i = k
    · subst k
      exact Or.inr (mirror_neg hc he)
    exact Or.inl (mirror_fixes (by rw [he,real_inner_smul_left,h.hf.ortho i k ek,mul_zero]))
  refine ⟨Equiv.swap i j,fun k => Or.inl ?_⟩
  by_cases hki : k = i
  · rw [hki,Equiv.swap_apply_left]
    exact mirror_swap one_ne_zero (by rwa [one_smul]) ((h.size i).trans (h.size j).symm)
  by_cases hkj : k = j
  · rw [hkj,Equiv.swap_apply_right]
    exact mirror_swap (c := (-1:ℝ)) (by norm_num) (by simp [e]) ((h.size j).trans (h.size i).symm)
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  exact mirror_fixes (by rw [e,inner_sub_left,h.hf.ortho i k (Ne.symm hki),
    h.hf.ortho j k (Ne.symm hkj),sub_zero])

lemma Square.allowed (h : Square f r) (hw : w ∈ panels f) : w.Allowed (cube f) := by
  have hm (i) : f i ∈ cube f := Submodule.subset_span (Set.mem_range_self i)
  constructor
  · rcases hw with rfl|rfl|⟨i,rfl⟩
    · exact Or.inr ⟨rfl,(cube f).neg_mem (hm 0)⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
  obtain ⟨p,hp⟩ := h.signed hw
  apply preserved
  rintro _ ⟨i,rfl⟩
  rcases hp i with e|e
  · exact e.symm ▸ hm _
  exact e.symm ▸ (cube f).neg_mem (hm _)

lemma SignedAxes.dual {T : V ≃ₗᵢ[ℝ] V} (h : SignedAxes f T) (r : ℝ) :
    SignedAxes (rescale r ∘ f) T := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun i => ?_⟩
  rcases hp i with e|e <;> simp [Function.comp_apply,rescale,map_smul,e]
end
end PolarHeat.PDE
