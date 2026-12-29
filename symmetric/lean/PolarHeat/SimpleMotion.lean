/-
The simple reflections on actual dual frequencies and the certificate rows.
-/
import PolarHeat.DominantMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic


lemma as_reflection (h : Diagram r a) (i) (x : V) :
    Harmonic.reflect (a i) x = reflection r (a i) x := by
  simp only [Harmonic.reflect,Mirror.linear_eq,h.self,reflection]
  rw [mul_div_mul_left _ _ two_ne_zero]

lemma push_frequency (h : Diagram r a) (i) (δ : ℤ) (l) :
    Harmonic.reflect (a i) (frequency r a δ l) = frequency r a δ (move l i) := by
  rw [frequency,frequency,rescale,rescale,map_smul,map_smul,as_reflection h,h.reflect]

lemma frequency_initial (T : Table n) (r : ℝ) (a : Fin n → V) (i) :
    frequency r a T.δ (T.M i) = fundamental T r a i := by
  unfold fundamental weight frequency weights rescale
  exact smul_comm ..

lemma frequency_neg (a : Fin n → V) (δ : ℤ) (l : Row n) :
    frequency r a δ (-l) = -frequency r a δ l := by
  simp only [frequency,combine_neg,rescale,smul_neg]

lemma propagate {P : V → Prop} (d : Diagram r a) (h : Orbits T)
    (hv : P (fundamental T r a T.first)) (hp : ∀ x, P x → ∀ i,P (Harmonic.reflect (a i) x))
    (hl : l ∈ T.waves) : P (frequency r a T.δ l) := by
  have he := (h.first.iff l).mp hl
  clear hl
  induction he with
  | start => rwa [frequency_initial]
  | step _ i ih => rw [← push_frequency d];exact hp _ ih i

def Symmetric (a : Fin n → V) (F : V → ℝ) :=
  ∀ x i, F (Harmonic.reflect (a i) x) = F x

structure Motion (a : Fin n → V) (R : ι → Factor V) : Prop where
  dual : ∀ x, integerOn (lattice a) x → ∀ i,integerOn (lattice a) (Harmonic.reflect (a i) x)
  cost : Symmetric a (energy R)

omit [Fintype ι] in
lemma Diagram.on_axis (g : Diagram r a) (h : Restricted r m a R)
    {P : (V ≃ₗᵢ[ℝ] V) → Prop} (hp : ∀ j,P (Harmonic.reflect (R j).a)) (i) :
    P (Harmonic.reflect (a i)) := by
  have hm : r • rescale r (a i) ∈ support a i := by
    rw [rescale,smul_inv_smul₀ g.pos.ne']
    exact ⟨_,.start,vertex_value a i⟩
  have he : Harmonic.reflect (rescale r (a i)) = Harmonic.reflect (a i) := by
    unfold Harmonic.reflect rescale Mirror.linear
    simp only [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero g.pos.ne'))]
  rw [← he]
  obtain ⟨j,hj|hj⟩ := (h.indices _).mpr ⟨_,hm⟩
  · rw [hj];exact hp _
  rw [hj,ClassicalType.Band.neg_reflect]
  exact hp _

lemma Diagram.motion (g : Diagram r a) (h : Restricted r m a R)
    (q : CentralForm R (lattice a)) (hy : Weyl R) : Motion a R := by
  constructor
  · exact fun x hx i => g.on_axis h (P := fun U => integerOn (lattice a) (U x))
      (fun j => Harmonic.stable q j hx) i
  exact fun x i => g.on_axis h (P := fun U => energy R (U x) = energy R x)
    (fun j => energy_invariant hy j x) i
end
end PolarHeat.Exceptional
