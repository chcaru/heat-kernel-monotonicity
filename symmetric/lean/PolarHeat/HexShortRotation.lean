/-
Exchange axes and rescale to identify the short subsystem with an A₂ system.
-/
import PolarHeat.HexCorootSystems

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

lemma short_rotate (h : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    HexFrame (3*r) v ((3:ℝ) • u) ∧ space ![v,(3:ℝ) • u] = ⊤ ∧
    rescale (3*r) ((3:ℝ) • u) = rescale r u ∧ thirdAxis ((3:ℝ) • u) = u := by
  have hr := h.pos
  refine ⟨⟨by positivity,h.last,?_,?_⟩,?_,?_,?_⟩
  · rw [norm_smul,mul_pow,h.first,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    ring
  · rw [real_inner_smul_right,real_inner_comm,h.ortho,mul_zero]
  · apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · have hu : (3:ℝ) • u ∈ space ![v,(3:ℝ) • u] := space_mem _ 1
      convert! (space _).smul_mem (1/3:ℝ) hu using 1
      simp [smul_smul]
    exact space_mem _ (0 : Fin 2)
  · unfold rescale
    module
  simp [thirdAxis,smul_smul]

theorem hex_short (h : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    let A := rescale r u
    let B := rescale (3*r) v
    triangle B A (4/(3*r)) ∧ periods B A = hex v ((3:ℝ) • u) ∧
    (∀ L, coweightTest L B A ↔ L ≤ hex u v) ∧
    periods B A ≤ hex u v ∧
    Nat.card (hex u v ⧸ (periods B A).comap (hex u v).subtype) = 3 := by
  obtain ⟨ha,hb,hc,hd⟩ := short_rotate h hs
  have hh := index_three ha
  rw [hd] at hh
  dsimp only
  rw [← hc,period_set ha]
  exact ⟨lengths ha,rfl,fun _ => by rw [coweight ha hb,hd],hh⟩
end
end PolarHeat.Enlarged
