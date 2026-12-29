/-
The scalar polar equation respects any symmetry of the weighted signed root list.
-/
import PolarHeat.TraceInvariant
import PolarHeat.FreeHeat

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {L : Submodule ℤ V} {G H : ℝ → V → ℝ} {t a δ : ℝ}


def Matches (T : V ≃ₗᵢ[ℝ] V) (r s : Factor V) : Prop :=
  r.m = s.m ∧ (T r.a = s.a ∨ T r.a = -s.a)

def Permutes (R : ι → Factor V) (T : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ e : Equiv.Perm ι, ∀ i, Matches T (R i) (R (e i))

variable {T : V ≃ₗᵢ[ℝ] V} {r s : Factor V}

omit [FiniteDimensional ℝ V] in
lemma Matches.signs (h : Matches T r s) (x : V) :
    T r.a = s.a ∧ r.phase x = s.phase (T x) ∨
    T r.a = -s.a ∧ r.phase x = -s.phase (T x) := by
  have he := T.inner_map_map r.a x
  rcases h.2 with e|e
  · exact Or.inl ⟨e,by rw [Factor.phase,Factor.phase,← he,e]⟩
  exact Or.inr ⟨e,by rw [Factor.phase,Factor.phase,← he,e,inner_neg_left,mul_neg]⟩

omit [FiniteDimensional ℝ V] in
lemma Matches.singular (h : Matches T r s) (x : V) : r.Singular x ↔ s.Singular (T x) := by
  rcases h.signs x with ⟨-,e⟩|⟨-,e⟩ <;> simp [Factor.Singular,e]

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma Permutes.free (h : Permutes R T) (hx : Free R x) : Free R (T x) := by
  obtain ⟨e,h⟩ := h
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact mt ((h i).singular x).mpr (hx i)

lemma Permutes.radial (h : Permutes R T) {f : V → ℝ} (hf : ContDiff ℝ 2 f) (x : V) :
    radialOp R (f ∘ T) x = radialOp R f (T x) := by
  obtain ⟨e,h⟩ := h
  refine congrArg₂ (· + ·) (rotate_trace T hf _ x) (Fintype.sum_equiv e _ _ ?_)
  intro i
  simp only [rotate_gradient T (hf.differentiable (by norm_num)),(h i).1]
  rcases (h i).signs x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,cot_eq_cos_div_sin,div_neg]

lemma Heat.rotate (h : Heat R G) (hw : Permutes R T) : Heat R (fun t => G t ∘ T) := by
  refine ⟨?_,?_,?_⟩
  · exact h.smooth.comp (f := fun z : ℝ × V => (z.1,T z.2))
      (contDiff_fst.prodMk (T.contDiff.comp contDiff_snd)).contDiffOn (fun _ ht => ht)
  · intro t ht i y hy
    obtain ⟨e,hw⟩ := hw
    have he := h.normal _ ht _ _ (((hw i).singular y).mp hy)
    rw [rotate_gradient T ((spatial_smooth h.smooth ht).differentiable (by norm_num))]
    rcases (hw i).2 with e' | e' <;> simp [e',he]
  intro t ht x hx
  rw [hw.radial (spatial_smooth h.smooth ht)]
  exact h.equation _ ht _ (hw.free hx)
end
end PolarHeat.PDE
