/-
Symmetric reference laws. One factor keeps the derivative strictly negative in the limit.
-/
import FirstFoot.InfinitePolar
import FirstFoot.Restricted

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {p q : IntegerLaw} {f : ℕ → IntegerLaw}

theorem Symmetric.zero (h : p.Symmetric) (θ : ℝ) : p.oddPart θ = 0 := by
  have he := p.odd_flip θ
  have he' : p.flip.oddPart θ = p.oddPart θ := by
    refine (p.flip.sine θ).unique ((p.sine θ).congr_fun fun i => ?_)
    rw [show p.flip.mass i = p.mass i from h i]
  linarith only [he,he']

theorem Symmetric.product (h : p.Symmetric) :
    (p.plus q).evenPart = fun θ => p.evenPart θ * q.evenPart θ := by
  funext θ
  rw [even_plus,h.zero,zero_mul,sub_zero]

theorem Symmetric.deriv (h : p.Symmetric) (q : IntegerLaw) (θ : ℝ) :
    (p.plus q).labelSine θ =
      p.labelSine θ*q.evenPart θ + p.evenPart θ*q.labelSine θ := by
  have hd := (p.plus q).even_deriv θ
  rw [h.product] at hd
  have he := hd.unique ((p.even_deriv θ).mul (q.even_deriv θ))
  linarith only [he]

structure DecreasingSymbol (p : IntegerLaw) : Prop where
  sym : p.Symmetric
  pos : ∀ θ ∈ Set.Ioo 0 π, 0 < p.evenPart θ
  strict : ∀ θ ∈ Set.Ioo 0 π, 0 < p.labelSine θ

theorem DecreasingSymbol.plus (hp : p.DecreasingSymbol) (hq : q.DecreasingSymbol) :
    (p.plus q).DecreasingSymbol := by
  refine ⟨hp.sym.plus hq.sym,?_,?_⟩
  · intro θ hθ
    rw [hp.sym.product]
    exact mul_pos (hp.pos θ hθ) (hq.pos θ hθ)
  intro θ hθ
  rw [hp.sym.deriv]
  exact add_pos (mul_pos (hp.strict θ hθ) (hq.pos θ hθ)) (mul_pos (hp.pos θ hθ) (hq.strict θ hθ))

theorem DecreasingSymbol.faces (hp : p.DecreasingSymbol) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    p.Faces θ 0 :=
  ⟨p.evenPart θ,hp.pos θ hθ,by simp,by simp [hp.sym.zero]⟩

theorem partial_sym (hf : ∀ i, (f i).DecreasingSymbol) (n : ℕ) : (partialLaw f n).Symmetric := by
  induction n with
  | zero => exact Symmetric.point
  | succ n ih => exact ih.plus (hf n).sym

theorem partial_pos (hf : ∀ i, (f i).DecreasingSymbol) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (n : ℕ) : 0 < (partialLaw f n).evenPart θ := by
  induction n with
  | zero => simp [partialLaw,even_point]
  | succ n ih =>
    rw [partialLaw,(partial_sym hf n).product]
    exact mul_pos ih ((hf n).pos θ hθ)

theorem partial_strict (hf : ∀ i, (f i).DecreasingSymbol) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (n : ℕ) (hn : 1 ≤ n) :
    (f 0).labelSine θ * (partialLaw f n).evenPart θ ≤
      (f 0).evenPart θ * (partialLaw f n).labelSine θ := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hz : point.labelSine θ = 0 := by
      have h := point.even_deriv θ
      rw [show point.evenPart = fun _ => 1 from funext even_point] at h
      linarith only [h.unique (hasDerivAt_const θ (1:ℝ))]
    rw [partialLaw,partialLaw,Symmetric.point.product,Symmetric.point.deriv,even_point,hz]
    simp [mul_comm,even_point]
  | succ n hn ih =>
    rw [partialLaw,(partial_sym hf n).product,(partial_sym hf n).deriv]
    have h := mul_le_mul_of_nonneg_right ih ((hf n).pos θ hθ).le
    have he := mul_pos ((hf 0).pos θ hθ) (mul_pos (partial_pos hf hθ n) ((hf n).strict θ hθ))
    linarith only [h,he]

theorem Active.decreasing (h : Active f) (hf : ∀ i, (f i).DecreasingSymbol) :
    h.law.DecreasingSymbol := by
  have hp (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 π) : 0 < h.law.evenPart θ :=
    h.positive_transform fun i => (hf i).faces hθ
  refine ⟨h.conv.symmetric (partial_sym hf),hp,?_⟩
  intro θ hθ
  have hle := le_of_tendsto_of_tendsto
    ((h.conv.cosine θ).const_mul ((f 0).labelSine θ))
    ((h.conv.labeled θ).const_mul ((f 0).evenPart θ))
    ((eventually_ge_atTop 1).mono (partial_strict hf hθ))
  exact pos_of_mul_pos_right ((mul_pos ((hf 0).strict θ hθ) (hp θ hθ)).trans_le hle)
    ((hf 0).pos θ hθ).le

end IntegerLaw

end
end HeatKernel.FirstFoot
