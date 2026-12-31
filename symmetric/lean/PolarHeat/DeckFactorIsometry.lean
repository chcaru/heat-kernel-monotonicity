/-
Every isometry commuting with all transvections induces an isometry of each single factor.
-/
import PolarHeat.SeparateDeck

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

variable (h : ∀ i, PointReflections (T i)) (j : ∀ i, PolarHeat.Joined (B i))
    {f : PiLp 2 B ≃ᵢ PiLp 2 B}
    (hf : ∀ e ∈ transvections (product T), ∀ x, e (f x) = f (e x))

include h j hf in
theorem factor (o : PiLp 2 B) (i : ι) :
    ∃ u : B i ≃ᵢ B i, (∀ x, f x i = u (x i)) ∧
      ∀ e ∈ transvections (T i), ∀ z, e (u z) = u (e z) := by
  classical
  let a := fun z : B i => WithLp.toLp 2 (Function.update o.ofLp i z)
  have ai (z) : a z i = z := by simp [a]
  have aj (r) (hr : r ≠ i) (x y) : a x r = a y r := by simp [a,hr]
  let g := fun z => f (a z) i
  have hu (x : PiLp 2 B) : f x i = g (x i) :=
    separate h j hf _ _ _ (ai _).symm
  have hm : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (f (a x) i) (f (a y) i) = _
    rw [← dist_one (f (a x)) (f (a y)) (fun r hr => separate h j hf r _ _ (aj r hr x y)),
      f.dist_eq,dist_one (a x) (a y) (fun r hr => aj r hr x y),ai,ai]
  have hs : Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := f.surjective (a y)
    exact ⟨x i,by rw [← hu,hx,ai]⟩
  refine ⟨⟨Equiv.ofBijective g ⟨hm.injective,hs⟩,hm⟩,hu,?_⟩
  intro e he z
  obtain ⟨u,hv,ue,_⟩ := independent h o.ofLp i e he
  change e (f (a z) i) = g (e z)
  rw [← ue,hf u hv,hu,ue,ai]

end PointReflections

end
end PolarHeat.Riemann
