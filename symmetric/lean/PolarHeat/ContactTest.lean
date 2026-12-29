/-
A fixed derivative must vanish at good times. Two ways to contradict this at short time.
-/
import PolarHeat.ContactLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {σ : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

variable {s : Finset V} [FiniteDimensional ℝ V] [DiscreteTopology L] [DiscreteTopology Q] [Fintype τ]

lemma Contact.gradient {K : ℝ → V → ℝ} (h : Contact L x) (hk : RegularKernel L K)
    {t : ℝ} (ht : t ∈ good L K) : fderiv ℝ (K t) x = 0 :=
  h.stationary ((hk.smooth _ ht.1).continuous_fderiv one_ne_zero)
    (fun _ _ hz => ht.2.normal (hk.periodic _ ht.1)
      ((hk.smooth _ ht.1).differentiable one_ne_zero _).hasFDerivAt hz)

lemma Contact.finite {K : ℝ → V → ℝ} (h : Contact L x) (hk : RegularKernel L K)
    {a : ℝ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hl : Tendsto (fun t => a t * fderiv ℝ (K t) x v) (𝓝[>] 0) (𝓝 b)) :
    (good L K).Finite := by
  apply hk.test (x := x) (v := v)
  · intro t ht
    rw [h.gradient hk ht]; rfl
  filter_upwards [hl.eventually_ne hb] with t ht
  intro he
  exact ht (by rw [he,mul_zero])

namespace Location

variable (h : Location L Q x s) (tr : Transversal L Q W) (p : SheetExpansion Q R σ G)
    (hk : RegularKernel L (totalKernel G W)) (hc : Contact L x)
include h tr p hk hc

theorem normal_test (hb : ∑ c ∈ s, -⟪x-c,v⟫ * amp R (x-c) ≠ 0) :
    (good L (totalKernel G W)).Finite :=
  hc.finite hk hb (h.normal tr p v)

theorem tangent_test (ht : ∀ c ∈ s, ⟪x-c,v⟫ = 0)
    (hb : ∑ c ∈ s, amp R (x-c) * ampSlope R (x-c) v ≠ 0) :
    (good L (totalKernel G W)).Finite :=
  hc.finite hk hb (h.tangent tr p ht)

end Location
end
end PolarHeat
