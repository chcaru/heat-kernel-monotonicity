/-
Packets supported on the vector orbit or the doubled-axis orbit.
-/
import PolarHeat.IndexedOrbit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

def axesSum (r : ℝ) (f : Fin (n+1) → V) (b : ℝ) (x : V) :=
  ∑ i, cos (2*π*(b*entry r f x i))

lemma Chart.axial (h : Chart r f) {b : ℝ} (hb : b ≠ 0) (ha : activePacket A)
    (hp : Paired f A)
    (hs : supportedAway A (fun u => ∃ i, u = b • rescale r (f i) ∨ u = -(b • rescale r (f i)))) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * axesSum r f b x := by
  let v := fun i => b • rescale r (f i)
  have he (i j) : ⟪v i,f j⟫ = b * (if i = j then 1 else 0) := by
    rw [show v i = _ from rfl,real_inner_smul_left,h.dual]
  have hu (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) : v i ≠ -v j := by
    intro hz
    have ht := he i i
    rw [hz,inner_neg_left,he,if_pos rfl] at ht
    split at ht <;> exact hb (by linarith)
  have hi : Set.InjOn v ↑(univ : Finset (Fin (n+1))) := by
    intro i _ j _ heq
    by_contra hn
    have ht := he i i
    rw [heq,he,if_pos rfl,if_neg (Ne.symm hn)] at ht
    exact hb (by linarith)
  have hc (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) : A.c (v i) = A.c (v j) := by
    simp only [v,rescale,smul_smul]
    exact hp.axis_equal _ _ _
  have h₀ : supportedAway A (fun u => ∃ i ∈ univ, u = v i ∨ u = -v i) := by
    intro u hu hn
    obtain ⟨i,hi⟩ := hs _ hu hn
    exact ⟨i,mem_univ _,hi⟩
  obtain ⟨a,hp,hy⟩ := indexed ha h₀ hc hi hu
  exact ⟨a,hp,fun x => by simp only [hy,v,Harmonic.wave,real_inner_smul_left,axesSum,entry]⟩

lemma Chart.dbl_of (h : Chart r f) (hv : Doubled f x) :
    ∃ i, x = dbl r f i ∨ x = -dbl r f i := by
  obtain ⟨i,hi⟩ := hv
  have he : magnitude f ((1/2:ℝ) • x) = unit i := by
    ext1 j
    rw [magnitude,real_inner_smul_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),
      ← magnitude,hi,twice,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨i,?_⟩
  rcases h.unit_of he with hh|hh
  · left
    rw [dbl,← hh,smul_smul];norm_num
  right
  have hf := congrArg ((2:ℝ) • ·) hh
  rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,smul_neg] at hf
  exact hf

end
end PolarHeat.ClassicalType
