/-
An explicitly located positive radial derivative at one of the three displayed representatives.
-/
import PolarHeat.SphereEdgeDirection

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

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
include h hj hk he

variable {τ : Type} {D : Spectrum V τ}

variable [FiniteDimensional ℝ V]

omit h hj hk he [FiniteDimensional ℝ V] in
lemma outward {F : StrongDual ℝ V} {u : ℝ} (hu : u < 1/3) (hv : F (direction f j k) < 0) :
    let x := f 0 + u • direction f j k
    ∃ z ∈ ({0,f 0+f j,f 0+f k} : Set V), 0 < F (x-z) := by
  intro x
  by_contra! a
  have h₀ := a 0 (by simp)
  have h₁ := a (f 0+f j) (by simp)
  have h₂ := a (f 0+f k) (by simp)
  have he : (x-0) + (x-(f 0+f j)) + (x-(f 0+f k)) =
      (3*u-1) • direction f j k := by
    dsimp [x,direction]
    module
  have ha := congrArg F he
  rw [map_add,map_add,map_smul,smul_eq_mul] at ha
  linarith [mul_pos_of_neg_of_neg (show 3*u-1 < 0 by linarith) hv]

theorem edge_witness (p : Formula r s f D) (hs : 1 ≤ s) (hn : 2 ≤ n)
    (hl : D.First (rate (minimum n r 0 s))) :
    ∀ᶠ u in 𝓝[<] (1/3:ℝ),
      let x := f 0 + u • direction f j k
      ∃ z ∈ ({0,f 0+f j,f 0+f k} : Set V), Nearest (even f) x z ∧
        ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) x (x-z) := by
  have ha := nearby h hj hk he p hs hn
  have hi : ∀ᶠ u in 𝓝 (1/3:ℝ), u ∈ Set.Icc (0:ℝ) (1/2) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,
    hi.filter_mono nhdsWithin_le_nhds]
    with u hu hd hb
  obtain ⟨z,hz,hv⟩ := outward hu hd
  intro x
  refine ⟨z,hz,?_,?_⟩
  · have hc := h.edge_line hj hk he hb
    rcases hz with rfl|rfl|hz
    · exact hc
    · exact h.edge_period hj hk he hc (Or.inl rfl)
    rw [Set.mem_singleton_iff.mp hz]
    exact h.edge_period hj hk he hc (Or.inr rfl)
  filter_upwards [(D.slope_limit hl x (x-z)).eventually (lt_mem_nhds hv)] with t ht
  exact pos_of_mul_pos_right ht (exp_pos _).le

end Spheres
end
end PolarHeat.ClassicalType
