/-
Write the heat equation using only derivatives of group values.
An ambient extension supplies spatial C² regularity, with no
conditions on the extension's time dependence or derivatives.
-/
import FirstFoot.GeometricFrame
import FirstFoot.GeometricRise

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

theorem Tangent.path {X : Mat n} (h : Tangent X) : PathInGroup X := by
  intro r
  have hs : star (r • X) = -(r • X) := by rw [star_smul,star_trivial,h.1,smul_neg]
  have ht : (r • X).trace = 0 := by rw [trace_smul,h.2,smul_zero]
  obtain ⟨v,U,hv⟩ := decompose hs
  rw [hv,trace_conj,traceless] at ht
  rw [hv,Turns.exp_conj,mem_specialUnitaryGroup_iff]
  obtain ⟨hm,hd⟩ := mem_specialUnitaryGroup_iff.mp (point_special ht)
  refine ⟨(unitary _).mul_mem ((unitary _).mul_mem U.property hm) ?_,?_⟩
  · exact ⟨by rw [star_star,U.property.2],by rw [star_star,U.property.1]⟩
  rw [det_mul,det_mul,hd,mul_one,← det_mul,U.property.2,det_one]

variable {ι : Type} [Fintype ι] {B : ι → Mat n}

def Frame.operator (h : Frame B) (H : SU n → ℝ) (g : SU n) : ℂ :=
  ∑ i, iteratedDeriv 2 (fun r : ℝ => (H (g * ray (B i) (h.tangent i).path r):ℂ)) 0

theorem Frame.operator_eq (h : Frame B) (b : Fin n) {H : SU n → ℝ} {G : Mat n → ℂ}
    (hg : Extension H G) (g : SU n) :
    h.operator H g = Geometric.laplace b G g.val := by
  rw [h.laplace b hg.smooth,Frame.operator]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← hg.values]
  rfl

structure ClassicalFlow (h : Frame B) (K : ℝ → SU n → ℝ) : Prop where
  smooth : ∀ s, 0 < s → ∃ G : Mat n → ℂ, ContDiff ℝ 2 G ∧ ∀ g : SU n, G g.val = (K s g : ℂ)
  central : ∀ s, 0 < s → ClassFunction (K s)
  continuous : ContinuousOn (fun p : ℝ × SU n => h.operator (K p.1) p.2)
    (Set.Ioi 0 ×ˢ Set.univ)
  heat : ∀ s, 0 < s → ∀ g : SU n, HasDerivAt (fun r => (K r g:ℂ)) (h.operator (K s) g) s

variable {h : Frame B} {K : ℝ → SU n → ℝ}

theorem ClassicalFlow.flow (hc : ClassicalFlow h K) (b : Fin n) : ∃ F, Flow b K F := by
  let F := fun s => if hs : 0 < s then (hc.smooth s hs).choose else (0 : Mat n → ℂ)
  have he (s : ℝ) (hs : 0 < s) : Extension (K s) (F s) := by
    unfold F
    rw [dif_pos hs]
    exact ⟨(hc.smooth s hs).choose_spec.1,(hc.smooth s hs).choose_spec.2,hc.central s hs⟩
  refine ⟨F,he,hc.continuous.congr ?_,?_⟩
  · exact fun p hp => (h.operator_eq b (he _ hp.1) p.2).symm
  · intro s hs g
    rw [← h.operator_eq b (he _ hs)]
    exact hc.heat s hs g

theorem ClassicalFlow.proportional (hc : ClassicalFlow h K) (hn : 0 < n) (h0 : OffPole K)
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, 0 < s → ∀ g, K s g = c * density s g := by
  obtain ⟨_,hf⟩ := hc.flow ⟨0,hn⟩
  exact hf.proportional h0 hp

end
end HeatKernel.FirstFoot.Geometric
