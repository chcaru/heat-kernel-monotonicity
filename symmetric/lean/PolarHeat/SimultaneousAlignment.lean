/-
Polar representatives obtained separately in two complementary tangent summands.
-/
import PolarHeat.SupportedRotations
import PolarHeat.RegularCentralizer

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

include h in
theorem align_summand {D : Submodule ℝ T} (s : M.Summand D) (hv : v ∈ D) :
    ∃ U ∈ (M.supported D).carrier, M.action U v ∈ F := by
  obtain ⟨a,-,he⟩ := M.regular h
  obtain ⟨U,hu,hc⟩ := (M.supported D).align a v
    (fun W hw => M.supported_flow s (M.supported_mem hw hv) a)
  exact ⟨U,hu,(he _).mp hc⟩

theorem side_align (p : M.Partition h S) (hv : v ∈ M.side S) :
    ∃ U ∈ (M.supported (M.side S)).carrier, ∃ x ∈ S, M.action U v = (x:T) := by
  obtain ⟨U,hu,hx⟩ := M.align_summand h (M.side_summand h p) hv
  exact ⟨U,hu,⟨M.action U v,hx⟩,(M.side_axis h).mp (M.supported_mem hu hv),rfl⟩

theorem align_both (p : M.Partition h S) (hv : v ∈ M.side S) (hw : w ∈ M.side Sᗮ) :
    ∃ U ∈ M.K, ∃ x ∈ S, ∃ y ∈ Sᗮ, M.action U v = (x:T) ∧ M.action U w = (y:T) := by
  obtain ⟨U,hu,x,hx,he⟩ := M.side_align h p hv
  obtain ⟨V,hV,y,hy,hf⟩ := M.side_align h (M.swap h p) hw
  refine ⟨U*V,M.K_mul hu.1 hV.1,x,hx,y,hy,?_,?_⟩
  · rw [M.action_mul hu.1 hV.1,hV.2 v (by rwa [M.side_orthogonal h (M.swap h p),
      orthogonal_orthogonal]),he]
  rw [M.action_mul hu.1 hV.1,hf,hu.2 _ (by rw [M.side_orthogonal h p];exact (M.side_axis h).mpr hy)]

end SymmetricPair
end
end PolarHeat
