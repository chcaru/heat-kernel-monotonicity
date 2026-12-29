/-
Strict metric heat order for the scaled G₂ chamber, including the two one-length specializations.
-/
import PolarHeat.HexSymmetry

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v x A B : V} {w : Mirror V} {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma both_zero {a b : ℝ} (h : a = 0) (k : b = 0) : a+b = 0 := by rw [h,k,zero_add]

lemma HexList.free (h : HexList R A B) (hb : 0 < ⟪B,x⟫)
    (hba : 3*⟪B,x⟫ < ⟪A,x⟫) (ha : ⟪A,x⟫ < 1/2) :
    mass R (bad x) = 0 := by
  obtain ⟨s,l,-,-,he⟩ := h
  rw [he _ (bad_even _)]
  have h₁ : shortHex A B (bad x) = 0 := by
    unfold shortHex pair
    repeat' first | apply both_zero | apply bad_zero
    all_goals simp only [real_inner_smul_left,inner_sub_left,inner_add_left]; linarith
  have h₂ : longHex A B (bad x) = 0 := by
    unfold longHex pair
    repeat' first | apply both_zero | apply bad_zero
    all_goals simp only [real_inner_smul_left,inner_sub_left,inner_add_left]; linarith
  rw [h₁,h₂,mul_zero,mul_zero,add_zero]

lemma HexList.mixed (h : HexList R A B) (hb : 0 < ⟪B,x⟫)
    (hba : 3*⟪B,x⟫ < ⟪A,x⟫) (ha : ⟪A,x⟫ < 1/2)
    (h1 : ⟪A,u⟫ = 1) (h2 : ⟪A,v⟫ = 0) (h3 : ⟪B,u⟫ = 0) (h4 : ⟪B,v⟫ = 1) :
    0 ≤ mass R (mixedTest x u v) := by
  obtain ⟨s,l,hs,hl,he⟩ := h
  rw [he _ (mixed_even _ _ _)]
  apply add_nonneg (mul_nonneg hs _) (mul_nonneg hl _)
  · have hd := diff_nonneg hb.le (by linarith : ⟪B,x⟫ < ⟪A,x⟫) ha.le
    simpa [shortHex,pair,mixedTest,real_inner_smul_left,inner_sub_left,inner_add_left,
      h1,h2,h3,h4,symDiff,sub_eq_add_neg,inner_neg_left] using hd
  · have hd := diff_nonneg (by linarith : 0 ≤ 3*⟪B,x⟫) hba ha.le
    simp [longHex,pair,mixedTest,real_inner_smul_left,inner_sub_left,inner_add_left,h1,h2,h3,h4]
    unfold symDiff at hd
    linarith

lemma mixed_comm (x p q : V) : mixedTest x p q = mixedTest x q p := by
  funext a
  rw [mixedTest,mixedTest,mul_comm ⟪a,p⟫]


lemma HexFrame.tests [FiniteDimensional ℝ V] (h : HexFrame r u v)
    (hs : space ![u,v] = ⊤) (hr : HexList R (rescale r u) (rescale (3*r) v)) :
    PanelTests ![u,v] (hex u v) R := by
  obtain ⟨D,hD⟩ := h.chamber
  have ha := D.allowed
  have hl := chamber_alone D
  rw [hD] at ha hl
  refine ⟨h.frame,hs,hl,ha,fun _ => h.invariant hr,?_,?_⟩
  · intro x hx
    obtain ⟨e1,e2,e3⟩ := h.coords hx
    exact hr.free e1 e2 e3
  intro x hx i j e
  obtain ⟨e1,e2,e3⟩ := h.coords hx
  obtain ⟨d1,d2,d3,d4⟩ := h.dual
  have hm := hr.mixed e1 e2 e3 d1 d2 d3 d4
  fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim | exact hm |
    rw [mixed_comm]; exact hm

open MeasureTheory

theorem hex_order [FiniteDimensional ℝ V] {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {μ : Measure X} {M : LocalFlats X (hex u v)}
    {K : ℝ → X → X → ℝ} {G : ℝ → V → ℝ} {t : ℝ}
    (p : SpectralSpace M μ K G) (h : PolarData (hex u v) R G)
    (hf : HexFrame r u v) (hs : space ![u,v] = ⊤)
    (hr : HexList R (rescale r u) (rescale (3*r) v)) (ht : 0 < t) :
    StrictlyDecreases (K t) := h.order p (hf.tests hs hr) ht
end
end PolarHeat.PDE
