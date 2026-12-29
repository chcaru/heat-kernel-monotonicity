/-
Resolve all possible first layer frequency shapes, using positivity at ties only after averaging.
-/
import PolarHeat.ModeSums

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


lemma weights (h : Family (n := 2) r s 0 m f R) :
    Weights (n := 2) r m s f R := ⟨h.toChart,h.short,h.middle.le,h.rows⟩

lemma whole [FiniteDimensional ℝ V] (h : Family (n := 2) r s 0 m f R) {e : ℝ}
    (he : e = minimum 2 r m s) (hA : Packet.Eigen (even f) R e A)
    (hm : ∀ v ∈ A.S, v ≠ 0 → energy R v = e) :
    Form (vector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)))
      (product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2))) A.poly
      (e = vectorPrice 2 m s / r) (e = halfPrice 2 m s / r) := by
  apply (polar h).sum hA.symmetric
  intro z hz
  by_cases h₀ : z = 0
  · refine ⟨0,0,12,?_,by simp,by simp⟩
    ext1 x
    simp [sum_apply,signs,h₀,Harmonic.wave];norm_num
  rcases ((weights h).bound (A.integrality hA.periodic hz) h₀).2
      ((hm z hz h₀).trans he) with ⟨hp,i,hi⟩|⟨hp,hw⟩
  · rw [normal_orbit h hi]
    exact ⟨4,0,0,by simp,fun _ => by rw [he,minimum,min_eq_left hp],by simp⟩
  rw [half_orbit (polar h).toAxes z (spin_wave h.toChart z) (hw 0) (hw 1) (hw 2)]
  exact ⟨0,12,0,by simp,by simp,fun _ => by rw [he,minimum,min_eq_right hp]⟩

lemma noncancel [FiniteDimensional ℝ V] {G : V → ℝ} {L : Submodule ℤ V}
    {T : (V → ℝ) →ₗ[ℝ] ℝ} {M e : ℝ} (q : Setting r m s a b c R L)
    (p : Moments L R e G T M) (hn : ¬∀ x,G x = G 0)
    (hf : Form (vector a b c) (product a b c) G (e = vectorPrice 2 m s/r)
      (e = halfPrice 2 m s/r)) :
    ∃ α β γ : ℝ, G = α • vector a b c + β • product a b c + γ • (1 : V → ℝ) ∧ β ≠ 8*α := by
  obtain ⟨α,β,γ,hg,h₁,h₂⟩ := hf
  refine ⟨α,β,γ,hg,fun he => ?_⟩
  have ha : α ≠ 0 := by
    intro hz
    apply hn
    simp [hg,he,hz]
  exact balance q p (h₁ ha) (h₂ (he ▸ mul_ne_zero (by norm_num) ha)) hg he
end
end PolarHeat.ClassicalType.Band
