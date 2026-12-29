/-
Averaging and summing a finite spectral layer with both support restrictions explicit.
-/
import PolarHeat.VectorOrbit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable {a b c x y z : V} {u v w t r m s : ℝ} {A : Packet V}
    {ι : Type} [Fintype ι] {R : ι → Factor V} {f : Fin 3 → V}


def Form (X Y G : V → ℝ) (P Q : Prop) :=
  ∃ α β γ : ℝ, G = α • X + β • Y + γ • (1 : V → ℝ) ∧ (α ≠ 0 → P) ∧ (β ≠ 0 → Q)

variable {P Q : Prop} {X Y G F : V → ℝ}

section
omit [InnerProductSpace ℝ V] [NormedAddCommGroup V]

lemma Form.add (h : Form X Y G P Q) (g : Form X Y F P Q) : Form X Y (G+F) P Q := by
  obtain ⟨α,β,γ,rfl,h₁,h₂⟩ := h
  obtain ⟨a,b,c,rfl,h₃,h₄⟩ := g
  refine ⟨α+a,β+b,γ+c,?_,?_,?_⟩
  · simp only [add_smul];abel
  · by_cases he : α = 0
    · simpa [he] using h₃
    exact fun _ => h₁ he
  by_cases he : β = 0
  · simpa [he] using h₄
  exact fun _ => h₂ he

lemma Form.smul (h : Form X Y G P Q) (c : ℝ) : Form X Y (c • G) P Q := by
  obtain ⟨α,β,γ,rfl,h₁,h₂⟩ := h
  refine ⟨c*α,c*β,c*γ,by simp only [smul_add,smul_smul],?_,?_⟩
  · exact fun h => h₁ fun e => h (by rw [e,mul_zero])
  exact fun h => h₂ fun e => h (by rw [e,mul_zero])

lemma Form.sum (U : Finset V) (H : V → V → ℝ) (f : ∀ z ∈ U, Form X Y (H z) P Q) :
    Form X Y (∑ z ∈ U, H z) P Q := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp,by simp,by simp⟩
  | @insert z U hz ih =>
    rw [sum_insert hz]
    exact (f z (by simp)).add (ih (fun v hv => f v (mem_insert_of_mem hv)))

end

lemma Polar.sum (q : Polar r m s a b c R) (h : A.Symmetric R)
    (he : ∀ z ∈ A.S, Form X Y (sumOrbit a b c (Harmonic.wave z)) P Q) :
    Form X Y A.poly P Q := by
  have hu : A.poly = ∑ v ∈ A.S, A.c v • Harmonic.wave v := by
    ext1 x
    simp [Packet.poly,Packet.weight,Finset.sum_apply]
  have hi := q.invariant h
  conv_lhs at hi => rw [hu]
  rw [map_sum] at hi
  have hb : Form X Y ((12:ℝ) • A.poly) P Q := by
    rw [← hi]
    exact Form.sum _ _ fun z hz => by rw [map_smul];exact (he z hz).smul _
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (12:ℝ) ≠ 0),one_smul]
    using hb.smul (12:ℝ)⁻¹
end
end PolarHeat.ClassicalType.Band
