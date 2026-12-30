/-
The coordinates and additive central character of each fundamental weight.
-/
import PolarHeat.CyclicSorted
import PolarHeat.AMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

def omega (r : ℝ) (e : Fin n → V) (s : Finset (Fin n)) := rescale r (vertex e s)

def Charge (e : Fin n → V) (x : V) (a : ℤ) :=
  ∀ i, ∃ z : ℤ, projection e x i = z - a/(n:ℝ)

variable {c f : ℤ}

lemma Charge.add (hx : Charge e x c) (hy : Charge e y f) : Charge e (x+y) (c+f) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  have he : projection e (x+y) i = projection e x i + projection e y i :=
    inner_add_right ..
  refine ⟨a+b,by rw [he,ha,hb,Int.cast_add,Int.cast_add]; ring⟩

lemma Charge.smul (hx : Charge e x c) (b : ℤ) : Charge e (b • x) (b*c) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  refine ⟨b*a,?_⟩
  rw [projection,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,Int.cast_mul,Int.cast_mul]
  rw [projection] at ha
  rw [ha]
  ring

lemma Charge.root (hx : Charge e x c) : integerOn (coroots e) x := by
  refine fun _ hz => integral_span ?_ hz
  rintro _ ⟨i,j,rfl⟩
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hx j
  refine ⟨a-b,?_⟩
  rw [real_inner_comm,inner_sub_left,Int.cast_sub]
  change projection e x i - projection e x j = _
  rw [ha,hb]
  ring

namespace Frame
variable (h : Frame r e)
include h

lemma omega_coord (s : Finset (Fin n)) (i : Fin n) :
    projection e (omega r e s) i = (if i ∈ s then 1 else 0) - s.card/(n:ℝ) := by
  rw [← h.entry,projection,omega,atIndex,rescale,rescale,real_inner_smul_right,
    real_inner_smul_left]

lemma charge (s : Finset (Fin n)) : Charge e (omega r e s) s.card := by
  intro i
  exact ⟨if i ∈ s then 1 else 0,by simp [h.omega_coord]⟩

end Frame
end
end PolarHeat.TypeA
