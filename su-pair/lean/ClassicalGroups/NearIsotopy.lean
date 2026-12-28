/-
Uniform invertibility and equivariance for a near-identity family preserving the group.
-/
import ClassicalGroups.Isotopy

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}

def Good (C : Set E) (u : ℝ × E → E) (t : ℝ) :=
  ∀ x ∈ S.K, ContDiffAt ℝ ∞ u (t,x) ∧ u (t,x) ∈ S.K ∧
    (x ∈ C → u (t,x) = x) ∧ ∀ g, u (t,S.a.act g x) = S.a.act g (u (t,x))

omit [IsTopologicalGroup G] in
theorem reversible [FiniteDimensional ℝ E] {u : ℝ × E → E} {C : Set E}
    (h0 : ∀ x, u (0,x) = x) (hu : ∀ x ∈ S.K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ u z)
    (hm : ∀ z, u z ∈ S.K ↔ z.2 ∈ S.K) (he : ∀ᶠ t in 𝓝 (0:ℝ), S.Good C u t) :
    ∃ v : ℝ × E → E, (∀ x ∈ S.K, v (0,x) = x) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), S.Good C v t ∧ ∀ x ∈ S.K, v (t,u (t,x)) = x ∧ u (t,v (t,x)) = x := by
  obtain ⟨v,h⟩ := reverse_near S.compact hu h0
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ S.K, ContDiffAt ℝ ∞ v (t,x) ∧
      v (t,u (t,x)) = x ∧ u (t,v (t,x)) = x := by
    apply tube (p := fun z => ContDiffAt ℝ ∞ v z ∧ v (z.1,u z) = z.2 ∧ u (z.1,v z) = z.2) S.compact
    intro x hx
    filter_upwards [(h x hx).1,(h x hx).2] with z hz h' using ⟨h'.1,hz,h'.2⟩
  refine ⟨v,fun x hx => ?_,?_⟩
  · simpa only [h0] using (ha.self_of_nhds x hx).2.1
  filter_upwards [ha,he] with t ht ht'
  refine ⟨fun x hx => ?_,fun x hx => (ht x hx).2⟩
  have hv : v (t,x) ∈ S.K := (hm (t,v (t,x))).mp (by rwa [(ht x hx).2.2])
  refine ⟨(ht x hx).1,hv,fun hc => ?_,fun g => ?_⟩
  · simpa only [(ht' x hx).2.2.1 hc] using (ht x hx).2.1
  · have hj := (ht _ (S.mem g hv)).2.1
    rw [(ht' _ hv).2.2.2 g,(ht x hx).2.2] at hj
    exact hj

end Scene
end
end HeatKernel.ClassicalGroups.Matching
