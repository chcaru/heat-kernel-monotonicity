/-
Conjugate flats through two common points by an element fixing both points, even at singular endpoints.
-/
import PolarHeat.EndpointSymmetry
import PolarHeat.RegularCentralizer
import PolarHeat.StabilizerMaximum

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T]
include h

theorem polar (w : T) : ∃ U ∈ M.K, M.action U w ∈ F := by
  obtain ⟨v,-,hv⟩ := M.regular h
  obtain ⟨U,hu,-,hc⟩ := M.align v w M.o (fun U _ _ => (M.bracket_mem _ _).2)
  exact ⟨U,hu,(hv _).mp hc⟩

/-- Cartan conjugacy with a second prescribed point. The two group elements
map the pole to that point and centralize their respective flats. -/
theorem common_flat {D : Submodule ℝ T} (hd : M.Flat D)
    (hu : U ∈ M.G) (hv : V ∈ M.G) (he : U M.o = V M.o)
    (h₁ : ∀ v ∈ F, Commute U (M.P v)) (h₂ : ∀ w ∈ D, Commute V (M.P w)) :
    ∃ W ∈ M.K, W (U M.o) = U M.o ∧ ∀ b ∈ D, M.action W b ∈ F := by
  obtain ⟨v,hv',hvf⟩ := M.regular h
  obtain ⟨w,hw',hwd⟩ := M.regular hd
  have hh (W) (hw : W ∈ M.K) (hy : W (U M.o) = U M.o) :
      ⁅M.P (M.action W w),M.P v⁆ (U M.o) = 0 := by
    refine M.fixes hu (M.bracket_mem _ _).1 (odd_bracket ?_ (M.odd_along hu (h₁ v hv')))
    have hi : U M.o = (W*V) M.o := by rw [mul_apply_eq_comp,← he,hy]
    rw [M.same_symmetry hu (M.mul hw.1 hv) hi]
    exact M.odd_transport hw hv (h₂ w hw')
  obtain ⟨W,hw,hy,hc⟩ := M.align v w (U M.o) hh
  refine ⟨W,hw,hy,?_⟩
  have hm := (hvf _).mp hc
  intro b hb
  apply h.central
  intro z hz
  have hi : M.action W (M.action (star W) z) = z := by
    rw [← M.action_mul hw (M.K_inv hw),(M.unitary hw.1).1,M.action_one]
  have ht : M.action (star W) z ∈ D := (hwd _).mp ((M.action_commute hw).mp (by
    rw [hi]
    exact h.abelian _ hz _ hm))
  have hj := (M.action_commute hw).mpr (hd.abelian b hb _ ht)
  rwa [hi] at hj

end SymmetricPair
end
end PolarHeat
