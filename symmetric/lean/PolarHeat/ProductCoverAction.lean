/-
Symmetries descend, the connected transvection group centralizes the discrete deck group, and every deck action separates.
-/
import PolarHeat.BaseUniformLifting
import PolarHeat.NoCompactHadamard
import PolarHeat.DiscreteDeck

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

variable {r : PiLp 2 B → X} [SimplyConnectedSpace (PiLp 2 B)]
    [CompactSpace X] (u : Symmetries X) (k : PolarHeat.Joined X) (c : LocalCover r)
include h j k u c

theorem descends (a b : PiLp 2 B) :
    r (product T a b) = u.flip (r a) (r b) :=
  (assembled h).respects (c.base_cover (MetricProduct.joined j) k) u a b

theorem fibers : PreservesFibers r (product T) := by
  intro a x y
  rw [descends h j u k c,descends h j u k c]
  exact (u.isometry _).injective.eq_iff

theorem action {g : PiLp 2 B → PiLp 2 B} (hg : Continuous g)
    (e : ∀ x, r (g x) = r x) :
    Isometry g ∧ Surjective g ∧
    (∀ w ∈ transvections (product T), ∀ x, w (g x) = g (w x)) ∧
    ∀ i, ∃ a : B i ≃ᵢ B i, (∀ x, g x i = a (x i)) ∧
      ∀ w ∈ transvections (T i), ∀ z, w (a z) = a (w z) := by
  let o := Classical.arbitrary (PiLp 2 B)
  haveI := joined_local (MetricProduct.joined j)
  obtain ⟨a,ha,hp⟩ := c.homogeneous (MetricProduct.joined j) o (g o) (e o)
  have eq : g = a :=
    c.2.1.eq_of_comp_eq hg a.continuous (funext (fun x => (e x).trans (hp x).symm)) o ha.symm
  subst g
  have b := fibers h j u k c
  exact ⟨a.isometry,a.surjective,
    fun _ => (assembled h).centralizes c.2.1 b a.continuous hp,
    fun i => splits_deck h j c b hp i o⟩

theorem nonpositive (i : ι) (a : Hadamard.Comparison (B i)) :
    Subsingleton (B i) ∨ Hadamard.HasLineFactor (B i) := by
  by_cases b : Hadamard.HasLineFactor (B i)
  · exact .inr b
  haveI := compact_factor h j c (fibers h j u k c) i a b
  exact .inl (Hadamard.subsingleton (h i) a)

end PointReflections

end
end PolarHeat.Riemann
