/-
Three explicit Euclidean presentations of the positive curved factors.
-/
import PolarHeat.FourOrder

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v x A B : V} {w : Mirror V} {ι : Type} [Fintype ι] {R : ι → Factor V}


inductive PositiveForm (R : ι → Factor V) : Submodule ℤ V → Prop
  | box {n : ℕ} (f : Fin (n+1) → V) (r : ℝ)
      (hf : Square f r) (hs : space f = ⊤) (hr : CubeList R (rescale r ∘ f)) :
      PositiveForm R (cube f)
  | triangle (u v : V) (r : ℝ) (hf : HexFrame r u v)
      (hs : space ![u,v] = ⊤) (hr : HexList R (rescale r u) (rescale (3*r) v)) :
      PositiveForm R (hex u v)
  | four (u v w z : V) (r : ℝ) (hu : Four.Quad r u v w z)
      (hs : space (Four.axes u v w z) = ⊤)
      (hr : Four.ListData R (rescale r u) (rescale r v) (rescale r w) (rescale r z)) :
      PositiveForm R (Four.lattice u v w z)

lemma PositiveForm.tests {L : Submodule ℤ V} [FiniteDimensional ℝ V] (h : PositiveForm R L) :
    ∃ (n : ℕ) (f : Fin (n+1) → V), PanelTests f L R := by
  cases h with
  | box _ _ hf hs hr => exact ⟨_,_,hr.tests hf hs⟩
  | triangle _ _ _ hf hs hr => exact ⟨_,_,hf.tests hs hr⟩
  | four _ _ _ _ _ hu hs hr => exact ⟨_,_,hu.tests hs hr⟩

open MeasureTheory

theorem PositiveForm.order [FiniteDimensional ℝ V] {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {μ : Measure X} {L : Submodule ℤ V} {M : LocalFlats X L}
    {K : ℝ → X → X → ℝ} {G : ℝ → V → ℝ}
    (h : PositiveForm R L) (p : SpectralSpace M μ K G) (hd : PolarData L R G)
    (t : ℝ) (ht : 0 < t) : StrictlyDecreases (K t) := by
  obtain ⟨_,_,ht'⟩ := h.tests
  exact hd.order p ht' ht

lemma square_two (hr : 0 < r) (hu : ‖u‖^2 = r) (hv : ‖v‖^2 = r) (h : ⟪u,v⟫ = 0) :
    Square ![u,v] r := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> simp [hu,hv,hr]
  · intro i j e
    fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim |
      simp [real_inner_comm u v,h]
  intro i
  fin_cases i <;> simp [hu,hv]

omit [InnerProductSpace ℝ V] in
lemma cube_two (u v : V) : cube ![u,v] = Submodule.span ℤ ({u,v} : Set V) := by
  unfold cube
  congr 1
  ext x
  simp [or_comm]

lemma list_two {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ g : V → ℝ, Function.Even g →
      mass R g = a * (g A + g B) + b * (g ((2:ℝ) • A) + g ((2:ℝ) • B)) + c * pair g A B) :
    CubeList R ![A,B] := by
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  intro g hg
  simp [he _ hg,Fin.sum_univ_two,pair_swap hg A B]
  ring
end
end PolarHeat.PDE
