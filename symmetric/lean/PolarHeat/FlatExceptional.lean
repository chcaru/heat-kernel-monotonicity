/-
The exceptional first-level calculation with zero multiplicities. Reflection invariance comes from the periods.
-/
import PolarHeat.FlatRay
import PolarHeat.ExceptionalBand

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic Module MeasureTheory

variable [FiniteDimensional ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) {L : Submodule ℤ V} {x y v : V} {t : ℝ}


open Exceptional

variable {n : ℕ} {a : Fin n → V} {r : ℝ}

omit [FiniteDimensional ℝ V] in
lemma allowed (g : Diagram r a) (i) :
    (Mirror.mk (a i) 0).Allowed (Exceptional.lattice a) := by
  refine ⟨.inl rfl,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := g.base_central.integer _ hz i
  change Harmonic.reflect (a i) z ∈ _
  rw [as_reflection g,reflection]
  rw [label,rescale,real_inner_smul_left,← div_eq_inv_mul] at hk
  rw [hk,Int.cast_smul_eq_zsmul]
  exact Submodule.sub_mem _ hz (Submodule.smul_mem _ k (g.base_central.axis i))

omit [FiniteDimensional ℝ V] in
lemma motion (g : Diagram r a) : Motion a (emptyRoots (V := V)) := by
  refine ⟨?_,fun x i => by simp [Harmonic.energy]⟩
  intro x hx i z hz
  obtain ⟨k,hk⟩ := hx _ ((allowed g i).2 _ hz)
  refine ⟨k,?_⟩
  rw [← hk]
  have he := (Mirror.mk (a i) 0).linear.inner_map_map x ((Mirror.mk (a i) 0).linear z)
  rw [Mirror.invol] at he
  exact he

theorem exceptional [DiscreteTopology (Exceptional.lattice a)]
    [IsZLattice ℝ (Exceptional.lattice a)] (g : Diagram r a) (t : ESeries n) :
    RayRise (Exceptional.lattice a) := by
  obtain ⟨_,D,d,p⟩ := packet (Exceptional.lattice a)
  have u : Setup t.table r 0 a emptyRoots :=
    ⟨t.certified,best t,g,le_rfl,fun _ _ => by simp [mass]⟩
  apply p.ray
  apply u.rise (motion g) d
  intro A _ he x i
  apply A.reflect
  intro y
  rw [he]
  apply D.layer_symmetry (f := Harmonic.reflect (a i))
  intro s hs z
  obtain ⟨c,-,h⟩ := p.scale _ hs
  simp only [h,flatKernel,Harmonic.reflect,(allowed g i).theta_eq]
end
end PolarHeat.FlatLaw
