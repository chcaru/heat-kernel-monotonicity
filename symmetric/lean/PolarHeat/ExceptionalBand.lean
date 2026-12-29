/-
Nonvanishing of the first spectral level at each exceptional metric foot.
-/
import PolarHeat.OrbitLift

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


lemma Diagram.base_central (g : Diagram r a) : Central r a (lattice a) (lattice a) := by
  refine ⟨le_rfl,fun i => Submodule.subset_span (Set.mem_range_self i),fun x hx i => ?_⟩
  refine TypeA.integral_span ?_ hx
  rintro _ ⟨j,rfl⟩
  exact ⟨cartan i j,by rw [rescale,real_inner_smul_left,g.gram,inv_mul_cancel_left₀ g.pos.ne']⟩

variable [FiniteDimensional ℝ V] [DiscreteTopology (lattice a)] [IsZLattice ℝ (lattice a)]
    {τ : Type} {D : Spectrum V τ}

theorem Setup.rise (h : Setup T r m a R) (b : Motion a R) (d : Law (lattice a) R D)
    (hc : ∀ A : Packet V, Packet.Eigen (lattice a) R (least T r a R) A →
      A.poly = D.layer (rate (least T r a R)) → Symmetric a A.c) :
    NormalRise (lattice a) D.profile := by
  have p := h.attained b
  obtain ⟨A,hA,he,hn,hm⟩ := d.first_packet p
  have g := h.diag.toData h.table.checked h.table.orbits h.diag.base_central
  apply d.first_rise p.lower (g.foot h.table.checked)
  rw [← he]
  exact h.moment b hA (hc _ hA he) hn hm

theorem Diagram.rise (g : Diagram r a) (t : ESeries n) (h : Restricted r m a R)
    (d : Law (lattice a) R D) : NormalRise (lattice a) D.profile := by
  have u : Setup t.table r m a R :=
    ⟨t.certified,best t,g,h.positive.le,g.rows h t.certified.checked t.certified.orbits⟩
  apply u.rise (g.motion h d.form d.weyl) d
  intro A hA _ x i
  have he := g.on_axis h (P := A.Symmetry) hA.symmetric i
  exact A.reflect he x
end
end PolarHeat.Exceptional
