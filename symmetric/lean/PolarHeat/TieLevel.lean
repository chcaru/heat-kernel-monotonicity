/-
Exact first level on the even lattice in rank three for every positive tied multiplicity.
-/
import PolarHeat.TieTests
import PolarHeat.RankThreeRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ}
variable [DiscreteTopology (even (n := 2) f)] [IsZLattice ℝ (even (n := 2) f)]

lemma equal_prices : vectorPrice 2 m s = halfPrice 2 m s ↔ s = 1+2*m := by
  norm_num [vectorPrice,halfPrice]
  constructor <;> intro <;> linarith

theorem tie_level (h : Family (n := 2) r s 0 m f R) (p : Law (even f) R D)
    (h₀ : ∀ x, D.layer 0 x = 1) (hs : s = 1+2*m) :
    let a := rescale r (f 0)
    let b := rescale r (f 1)
    let c := rescale r (f 2)
    D.layer (rate (minimum 2 r m s)) = vecMult m • vector a b c +
      spinMult m • product a b c + vecMult m • (1 : V → ℝ) := by
  have ha := (weights h).attained
  obtain ⟨A,hA,he,_,hm⟩ := p.first_packet ha
  have hf := whole h rfl hA hm
  rw [he] at hf
  obtain ⟨α,β,γ,hg,_,_⟩ := hf
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨n,hn⟩ := p.dimensions
  obtain ⟨μ,pr,K,b₀⟩ := exists_average (even f)
  obtain ⟨T,ht,_⟩ := p.normalized_moments ha.positive h₀ hn b₀
  have hv : minimum 2 r m s = vectorPrice 2 m s/r := by
    rw [minimum,← equal_prices.mpr hs,min_self]
  have hp : minimum 2 r m s = halfPrice 2 m s/r := by rwa [← equal_prices.mpr hs]
  obtain ⟨hα,hβ,hγ⟩ := exact_balance (setting h) ht hv hp hs hg
  rw [hγ,hα,hβ] at hg
  exact hg

theorem grassmannian_level (h : Family (n := 2) r 3 0 1 f R) (p : Law (even f) R D)
    (h₀ : ∀ x, D.layer 0 x = 1) :
    let a := rescale r (f 0)
    let b := rescale r (f 1)
    let c := rescale r (f 2)
    D.layer (rate (minimum 2 r 1 3)) =
      (84:ℝ) • product a b c + (44:ℝ) • unitVector a b c := by
  rw [tie_level h p h₀ (by norm_num)]
  ext1 x
  simp only [Pi.add_apply,Pi.smul_apply,unitVector,smul_eq_mul,vecMult,spinMult]
  ring

end
end PolarHeat.ClassicalType.Band
