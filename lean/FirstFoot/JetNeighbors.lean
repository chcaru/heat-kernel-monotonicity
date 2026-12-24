/-
Construct coupled paths using only product values and the bilinear equation.
-/
import FirstFoot.JetSheet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

def Represents {n : ℕ} (X : Path n) (S θ : ℝ) (A : Sheet) :=
  ∀ t (ht : 0 < t), Expansion (X.tail ht) S θ (A.P t)

def Neighbors {n m : ℕ} (X : Path n) (Y : Path m) (S R σ : ℝ) :=
  ∃ A B, Represents X S π A ∧ Represents Y R 0 B ∧ Bilinear σ A B

variable {n m : ℕ} {X : Path n} {Y : Path m} {S R σ : ℝ}

theorem Neighbors.coupled (h : Neighbors X Y S R σ) : Coupled X Y S R σ := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  intro i
  refine ⟨fun s => A.P s (X.X s i),fun s => B.P s (X.X s i),?_,?_⟩
  · intro t ht
    have hd := X.velocity i t ht
    exact ⟨_,_,A.chain ht hd,B.chain ht hd,he.jets ht _⟩
  · intro t ht
    exact ⟨(ha t ht).root (A.horizontal t ht) i,(hb t ht).value (B.horizontal t ht) _⟩

def Neighbors.upper (h : Neighbors X Y S R 1) :=
  h.coupled.trajectory (by norm_num)

def Neighbors.lower (h : Neighbors X Y S R (-1)) :=
  h.coupled.trajectory (by norm_num)

theorem Neighbors.upper_speed (h : Neighbors X Y S R 1) {t : ℝ} (ht : 0 < t) (i : ℤ) :
    X.v t i / 2 = drift (X.X t) i + (S-R) - ((Y.row t ht).tilt ht (X.X t i)).mean :=
  h.coupled.speed ht i

theorem Neighbors.adjacent (h : Neighbors X Y S R 1)
    {r : ℕ} {Z : Path r} {U V τ : ℝ} (k : Neighbors Y Z U V τ) (ht : τ^2 = 1) :
    Adjacent (S-R) (k.coupled.trajectory ht) h.upper := by
  intro t hp
  exact ⟨_,field (X.tail hp),h.upper_speed hp⟩

end Jets

end
end HeatKernel.FirstFoot
