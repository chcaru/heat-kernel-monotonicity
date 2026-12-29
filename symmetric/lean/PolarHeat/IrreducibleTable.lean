/-
Coordinate descriptions of irreducible restricted root systems and the
list in the manuscript. No period-lattice options are input here.
-/
import PolarHeat.RankOne
import PolarHeat.DoubleCover
import PolarHeat.TriangularTypes
import PolarHeat.FourPeriods
import PolarHeat.ExceptionalLattice

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {L Q H : Submodule ℤ V} {x y z : V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


inductive ESeries : ℕ → Type
  | six : ESeries 6
  | seven : ESeries 7
  | eight : ESeries 8

def ESeries.table {n} : ESeries n → Exceptional.Table n
  | .six => Exceptional.E6
  | .seven => Exceptional.E7
  | .eight => Exceptional.E8

theorem ESeries.certified {n} (a : ESeries n) : Exceptional.Certified a.table := by
  cases a
  · exact Exceptional.certified6
  · exact Exceptional.certified7
  exact Exceptional.certified8

/-- The input consists of the scaled Euclidean coordinates of the roots,
their multiplicities, and the identification of the family. A3 covers D3.
For BC1 use the rank-one description. -/
inductive Cartan (R : ι → Factor V) : Type
  | line {r s l : ℝ} {u : Fin 1 → V} (a : ClassicalType.LineFamily r s l u R)
  | triangular {r s l : ℝ} {u v : V} (a : Triangular r s l u v R)
  | four {r s l : ℝ} {b : Fin 4 → V} (a : ClassicalType.FFamily r s l b R)
  | a {n : ℕ} {r m : ℝ} {e : Fin n → V} (a : TypeA.Family r m e R)
  | signed {n : ℕ} {r s l m : ℝ} {f : Fin (n+1) → V} (a : ClassicalType.Family r s l m f R)
  | exceptional {n : ℕ} {r m : ℝ} {a : Fin n → V} (t : ESeries n) (d : Exceptional.Diagram r a)
      (h : Exceptional.Restricted r m a R)

namespace Cartan

def Listed (c : Cartan R) (L : Submodule ℤ V) : Prop :=
  match c with
  | .line _ | .triangular _ | .four _ => True
  | .a (n := n) _ => n = 4 ∧ TypeA.DoubleCover L (corootSpan R)
  | .signed (f := f) (s := s) (l := l) _ => ClassicalType.Listed f s l L
  | .exceptional .. => False

theorem positive (c : Cartan R) (p : CentralForm R L) (hl : c.Listed L) : PositiveForm R L := by
  cases c with
  | line a => exact a.positive_form p
  | triangular a => exact a.positive_form p
  | four a => exact a.positive_form p
  | a a =>
    simp only [Listed,a.lattice p.toSimple] at hl
    exact (a.model p).positive p.nonzero ((a.model p).index.mpr hl)
  | signed a => exact (a.model p).positive_form a.toRange hl
  | exceptional => exact False.elim hl


variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

/-- Local heat-equation and regular-interior inputs for the contact
used at the simply connected lattice. -/
def Edge (c : Cartan R) (G : ℝ → V → ℝ) : Prop :=
  match c with
  | .line _ | .triangular _ | .four _ => True
  | .a (e := e) _ => TypeA.Edge e R G
  | .signed (f := f) (s := s) (m := m) _ => ClassicalType.Edge f R G s m
  | .exceptional (a := axes) t _ _ =>
    let w := Exceptional.weights t.table axes
    Face.LocalModel R G (t.table.e.point w) (t.table.e.direction w)

theorem finite [DiscreteTopology L] (c : Cartan R) (p : CentralForm R L)
    (hc : CentralTests R L (corootSpan R)) (hn : ¬c.Listed L) (hk : RegularKernel L G)
    (h : L = corootSpan R → c.Edge G) : (good L G).Finite := by
  cases c with
  | line | triangular | four => exact (hn trivial).elim
  | a a =>
    simp only [Listed,a.lattice p.toSimple,Edge] at hc hn h
    exact (a.model p).finite hc (fun he => hn ((a.model p).index.mp he)) hk h
  | signed a =>
    simp only [a.lattice p.toSimple,Edge] at hc h
    exact (a.model p).finite a.toRange hc hn hk p.toSimple
      (fun hl he _ => h (by simp [ClassicalType.base,hl,he]))
  | exceptional t d g =>
    rw [d.lattice_eq g] at hc h
    exact t.certified.finite d g (d.central g p) hc hk h


theorem simply_connected [DiscreteTopology L] (c : Cartan R) (p : CentralForm R L)
    (hc : CentralTests R L (corootSpan R)) (hn : ¬c.Listed L) : L = corootSpan R := by
  cases c with
  | line | triangular | four => exact (hn trivial).elim
  | a a =>
    rw [a.lattice p.toSimple] at hc ⊢
    simp only [Listed,a.lattice p.toSimple] at hn
    exact (a.model p).alternative hc (fun he => hn ((a.model p).index.mp he))
  | signed a =>
    rw [a.lattice p.toSimple] at hc ⊢
    obtain ⟨-,hl,-,he⟩ := (a.model p).alternative a.toRange hc hn
    simp [ClassicalType.base,hl,he]
  | exceptional t d g =>
    rw [d.lattice_eq g] at hc ⊢
    exact (t.certified.contact d (d.central g p) hc).1

end Cartan
end
end PolarHeat
