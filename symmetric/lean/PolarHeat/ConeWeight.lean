/-
One-sided weight on incident walls, homogeneous on the full flat.
-/
import PolarHeat.MovingPulse

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

def thru (R : ι → Factor V) (q : V) :=
  univ.filter fun i => ⟪(R i).a,q⟫ = 0

lemma mem_thru {i : ι} : i ∈ thru R q ↔ ⟪(R i).a,q⟫ = 0 := by simp [thru]

lemma mem_walls {i : ι} : i ∈ walls R q ↔ |⟪(R i).a,q⟫| = 1 := by simp [walls]

lemma partition (e : Line R q d) [DecidableEq ι] :
    incident R q = thru R q ∪ walls R q := by
  ext i
  rw [mem_inc,inc_cases e,Finset.mem_union,mem_thru,mem_walls]

lemma separated (R : ι → Factor V) (q : V) :
    Disjoint (thru R q) (walls R q) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  simpa [mem_thru.mp hi] using mem_walls.mp hj

def mult (r : Factor V) : ℕ := ⌊r.m⌋₊

def height (R : ι → Factor V) (J : Finset ι) := ∑ i ∈ J, mult (R i)

def side (q a x : V) : ℝ :=
  if ⟪a,q⟫ = 0 then |⟪a,x⟫| else max (-⟪a,q⟫ * ⟪a,x⟫) 0

def weight (R : ι → Factor V) (q : V) (J : Finset ι) (x : V) :=
  ∏ i ∈ J, side q (R i).a x ^ mult (R i)

abbrev W (R : ι → Factor V) (q : V) := weight R q (incident R q)
abbrev D0 (R : ι → Factor V) (q : V) := weight R q (thru R q)

lemma weight_split (e : Line R q d) (x : V) :
    W R q x = D0 R q x * weight R q (walls R q) x := by
  classical
  unfold W D0 weight
  rw [partition e,prod_union (separated _ _)]

variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

lemma mult_eq (h : StarFlow R G) (i : ι) : (mult (R i) : ℝ) = (R i).m := by
  obtain ⟨m,hm⟩ := h.integral i
  simp [mult,hm]

lemma height_eq (h : StarFlow R G) (J : Finset ι) :
    (height R J : ℝ) = ∑ i ∈ J, (R i).m := by simp [height,mult_eq h]

lemma degree_eq (h : StarFlow R G) (q : V) :
    degree R q = height R (incident R q) := (height_eq h _).symm

lemma height_split (h : StarFlow R G) (e : Line R q d) :
    degree R q = height R (thru R q) + (∑ i ∈ walls R q, (R i).m) := by
  classical
  rw [degree,partition e,sum_union (separated _ _),height_eq h]
end
end PolarHeat.Stratum
