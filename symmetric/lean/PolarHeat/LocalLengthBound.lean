/-
Local contraction controls the endpoint distance along an arbitrary C¹ path in an intrinsic Riemannian manifold.
-/
import PolarHeat.IntrinsicJoining
import PolarHeat.CoverIsometries

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]

open Set Metric
open scoped ENNReal
variable {Y : Type} [MetricSpace Y]

namespace LocalCover

variable {f : X → Y} {γ : ℝ → X}
def Contracts (f : X → Y) :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ a ∈ U, ∀ b ∈ U, dist (f a) (f b) ≤ dist a b

theorem Contracts.bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X] (hf : Contracts f)
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Set.Icc 0 1)) :
    edist (f (γ 0)) (f (γ 1)) ≤ pathELength 𝓘(ℝ,E) γ 0 1 := by
  choose U ho he hu using hf
  let p := (Set.Icc (0:ℝ) 1).restrict γ
  have hp : Continuous p := continuousOn_iff_continuous_restrict.mp hc.continuousOn
  obtain ⟨t,h0,hm,⟨m,h1⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (zero_le_one : (0:ℝ) ≤ 1)
      (c:=fun x => p ⁻¹' U x) (fun x => (ho x).preimage hp)
      (fun s _ => mem_iUnion.mpr ⟨p s,he _⟩)
  have h (n : ℕ) : edist (f (γ 0)) (f (γ (t n))) ≤ pathELength 𝓘(ℝ,E) γ 0 (t n) := by
    induction n with
    | zero => rw [h0,edist_self,pathELength_self]
    | succ n ih =>
      obtain ⟨x,hx⟩ := hs n
      have hn := hm (Nat.le_succ n)
      have hj : edist (f (γ (t n))) (f (γ (t (n+1)))) ≤ edist (γ (t n)) (γ (t (n+1))) := by
        rw [edist_dist,edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (hu x _ (hx (Set.left_mem_Icc.mpr hn)) _ (hx (Set.right_mem_Icc.mpr hn)))
      rw [IsRiemannianManifold.out («I»:=𝓘(ℝ,E)) (γ (t n))] at hj
      have h' := riemannianEDist_le_pathELength (hc.mono
        (Set.Icc_subset_Icc (t n).property.1 (t (n+1)).property.2)) rfl rfl hn
      rw [← pathELength_add (t n).property.1 hn]
      exact (edist_triangle _ _ _).trans (add_le_add ih (hj.trans h'))
  simpa only [h1 m le_rfl] using h m

end LocalCover

end
end PolarHeat.Riemann
