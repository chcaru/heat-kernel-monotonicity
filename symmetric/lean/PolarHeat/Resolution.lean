/-
From a spectral resolution on the metric space to a positive flat expansion on a translation orbit.
-/
import PolarHeat.StackedSpectrum

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

variable {X : Type*} {K : ℝ → X → X → ℝ}
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- One Hilbert space per eigenspace. Evaluation vectors may be taken in complexified
eigenspaces, with the volume convention used in the heat kernel. -/
structure Resolution (K : ℝ → X → X → ℝ) (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] where
  rate : ι → ℝ
  ev : ∀ i, X → E i
  nonneg : ∀ i, 0 ≤ rate i
  finite : ∀ B, {i | rate i ≤ B}.Finite
  expansion : ∀ t, 0 < t → ∀ x y, HasSum
    (fun i => (inner ℂ (ev i x) (ev i y)).re * exp (-rate i * t)) (K t x y)

namespace Resolution

variable (D : Resolution K E)

lemma diagonal (ht : 0 < t) (a : X) :
    Summable fun i => ‖D.ev i a‖ ^ 2 * exp (-D.rate i * t) := by
  refine (D.expansion _ ht a a).summable.congr fun i => ?_
  have he : inner ℂ (D.ev i a) (D.ev i a) = ((‖D.ev i a‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [he,Complex.ofReal_re]

variable [FiniteDimensional ℝ V] [∀ i, FiniteDimensional ℂ (E i)] {a : X} {f : V → X}

def Motion (a : X) (f : V → X) : Prop :=
  ∀ i, ∃ A : Orbit V (E i), A.Energy (D.rate i) ∧
    ∀ x, D.ev i (f x) = A.U x (D.ev i a)

theorem bands (h : D.Motion a f) :
    ∃ B : Bands V ι, ∀ t, 0 < t → ∀ x, K t a (f x) = B.spectrum.profile t x := by
  have hb (i : ι) : ∃ B : Band V, B.rate = D.rate i ∧ B.mass = ‖D.ev i a‖ ^ 2 ∧
      ∀ x, B.value x = (inner ℂ (D.ev i a) (D.ev i (f x))).re := by
    obtain ⟨A,he,hf⟩ := h i
    obtain ⟨B,hr,hm,hb⟩ := A.decompose (D.ev i a) (D.nonneg i) he
    exact ⟨B,hr,hm,fun x => (hb x).trans (by rw [hf x])⟩
  choose B hr hm he using hb
  let U : Bands V ι := ⟨B,fun b => by simp only [hr]; exact D.finite b,
    fun t ht => by simp only [hr,hm]; exact D.diagonal ht a⟩
  refine ⟨U,fun t ht x => ?_⟩
  rw [U.value ht,← (D.expansion t ht a (f x)).tsum_eq]
  exact tsum_congr fun i => by simp only [U,hr,he]

end Resolution
end
end PolarHeat
