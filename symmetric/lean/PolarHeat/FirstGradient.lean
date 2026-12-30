/-
A late rise from the first nonzero gradient at the point, allowing earlier nonconstant bands.
-/
import PolarHeat.SineThreshold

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

namespace Full

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ} {b t : ℝ}

def VanishBefore (D : Spectrum V τ) (x : V) (t : ℝ) :=
  ∀ a, a < t → fderiv ℝ (D.layer a) x = 0

omit [FiniteDimensional ℝ V] in
lemma constant_before (h : D.First t) (x : V) : VanishBefore D x t := by
  intro a ha
  rw [show D.layer a = fun _ => D.layer a 0 from funext (h a ha),fderiv_const_apply]

lemma point_limit (h : VanishBefore D x t) (v : V) :
    Tendsto (fun u => exp (t*u) * fderiv ℝ (D.profile u) x v) atTop
      (𝓝 (fderiv ℝ (D.layer t) x v)) := by
  rw [D.layer_derivative,Spectrum.layer_mass]
  have he (a) (ha : a < t) : ((D.step (0,v)).series x).mass a = 0 := by
    rw [← Spectrum.layer_mass,← D.layer_derivative,h a ha]
    rfl
  refine (((D.step (0,v)).series x).asymptotic he).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [D.slope hu,Spectrum.value _ hu]

lemma point_rise (h : Chart r f) (hn : 2 ≤ n) (he : VanishBefore D (center f) t)
    (hg : Gradient f (fderiv ℝ (D.layer t) (center f)) b) (hb : b ≠ 0) :
    NormalRise (half f) D.profile := by
  have ht := hg.opposite hn hb
  obtain ⟨hz,hh⟩ := full_cell h hn
  have hd : ∃ z, Nearest (half f) (center f) z ∧
      0 < fderiv ℝ (D.layer t) (center f) (center f-z) := by
    rcases (mul_neg_iff.mp ht) with ⟨hp,_⟩|⟨_,hp⟩
    · exact ⟨0,hz,by rwa [sub_zero]⟩
    exact ⟨halfSum f,hh,hp⟩
  obtain ⟨z,hz,hp⟩ := hd
  refine ⟨_,z,hz,?_⟩
  exact ((point_limit he _).eventually (lt_mem_nhds hp)).mono fun u hu =>
    pos_of_mul_pos_right hu (exp_pos _).le

end Full

end
end PolarHeat.ClassicalType
