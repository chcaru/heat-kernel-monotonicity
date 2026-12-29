/-
Attach the Gaussian fields at the final sampling time to the short evolution.
-/
import PolarHeat.TerminalField

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section


open MeasureTheory

variable {X : Type} [TopologicalSpace X]



variable {E : Average X} {p : Coordinates X} {s : Slice X} {D ε t τ A a b L C₀ : ℝ}
    {I J : ℝ → ℝ}

def collect (E : Average X) (p : Coordinates X) (s : Slice X)
    (I J : ℝ → ℝ) (ε : ℝ) : Readout :=
  ⟨I,J,E.val (p.adjust s),E.val (p.linear s),E.val (p.shift ε * s.mass)⟩

lemma estimates_of_field (hc : 0 ≤ C₀) (hd : 0 ≤ D)
    (hA : A+2 ≤ C₀) (hD : 2*(D+3) ≤ C₀)
    (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) (ht' : t ≤ 1) (hτ : t ≤ τ)
    (hu : C₀*(ε*t) ≤ 1/6)
    (h : Envelope p s t ε τ a b L A (I 0)) (hs : Stein E p s (ε*t) D)
    (hf : Flow I J (ε*t) C₀) (hi : I (ε*t) = E.val s.mass)
    (hj : J (ε*t) = E.val s.tangent + E.val (p.adjust s))
    (hn : ∀ x, 0 ≤ p.shift ε x * s.mass x) :
    Estimates (collect E p s I J ε) t ε τ a b L C₀ := by
  have hm := (hf.deltas (mul_pos he ht).le hc hu).2.2
  rw [hi] at hm
  have hp : 0 < E.val s.mass := by linarith [hf.pos]
  refine ⟨hf,?_,?_,?_,?_⟩ <;> simp only [collect,hi,hj]
  · have h₀ := E.weighted (f := p.adjust s) (g := s.mass) (a := A) (b := 0)
      (fun x => by simpa using h.correction x)
    linarith only [h₀,mul_le_mul_of_nonneg_right (show A ≤ C₀ by linarith) hp.le]
  · rw [add_sub_cancel_right,hs.tangent]
    field_simp
  · exact (second_bound h hs he he' ht ht' hp hm hd).trans (by gcongr)
  rw [← hs.terminal he he' ht]
  have hb := jet_bound h E
  simp only [remainder,map_sub,map_smul,smul_eq_mul] at hb
  refine hb.trans ?_
  have hw : 0 ≤ E.val (p.shift ε * s.mass) := E.pos hn
  have h₁ := mul_le_mul_of_nonneg_left hm (mul_pos he ht).le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ he.le) hp.le
  have htτ := ht.trans_le hτ
  have h₃ := mul_le_mul_of_nonneg_right hA
    (show 0 ≤ ε*τ*E.val s.mass + E.val (p.shift ε * s.mass) by positivity)
  linarith only [h₁,h₂,h₃,hw]
end
end PolarHeat.Face
