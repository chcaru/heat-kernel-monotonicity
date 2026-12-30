/-
A transitive frequency set yields an orbit sum with a strictly positive coefficient.
-/
import PolarHeat.ReflectedWeights

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (A : Packet V) {T : Finset V} {f : V → ℝ}
namespace Packet

omit [InnerProductSpace ℝ V] in
theorem supported (ha : ∃ v ∈ A.S, v ≠ 0) (hs : ∀ v ∈ A.S, v ≠ 0 → v ∈ T)
    (ht : 0 ∉ T) (he : ∀ u ∈ T, ∀ v ∈ T, A.c u = A.c v) :
    ∃ a : ℝ, 0 < a ∧ ∀ f : V → ℝ, A.weight f = A.c 0*f 0 + a*∑ v ∈ T, f v := by
  classical
  obtain ⟨u,hu,h₀⟩ := ha
  refine ⟨A.c u,A.pos u hu,fun f => ?_⟩
  have heq : A.weight f = ∑ v ∈ insert 0 T, A.c v * f v := by
    refine sum_subset (s₁ := A.S) ?_ (fun v _ hv => by rw [A.outside v hv,zero_mul])
    intro v hv
    by_cases hn : v = 0
    · simp [hn]
    exact mem_insert_of_mem (hs v hv hn)
  rw [heq,sum_insert ht,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun v hv => by rw [he u (hs u hu h₀) v hv])

theorem orbit_sum (ha : ∃ v ∈ A.S, v ≠ 0) (hs : ∀ v ∈ A.S, v ≠ 0 → v ∈ T)
    (ht : 0 ∉ T) (he : ∀ u ∈ T, ∀ v ∈ T, A.c u = A.c v) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * ∑ v ∈ T, wave v x := by
  obtain ⟨a,hp,h⟩ := A.supported ha hs ht he
  refine ⟨a,hp,fun x => ?_⟩
  rw [poly,h]
  simp [wave]

end Packet
end
end PolarHeat.Harmonic
