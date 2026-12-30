/-
The actual vector level on the even-sum period lattice, with the same test for the flat specialization.
-/
import PolarHeat.AxialPacket
import PolarHeat.CyclicTerms
import PolarHeat.SignedBand

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

variable [DiscreteTopology (even f)] [IsZLattice ℝ (even f)]

theorem Weights.vector_term (h : Weights r m s f R) (law : Law (even f) R D)
    (hp : vectorPrice n m s < halfPrice n m s)
    (hw : ∀ A : Packet V, A.Symmetric R → A.poly = D.layer (rate (minimum n r m s)) →
      Paired f A) :
    TypeA.Leading D (minimum n r m s) (axesSum r f 1) := by
  obtain ⟨A,hA,he,ha,hf⟩ := law.first_packet h.attained
  have hz (v) (hv : v ∈ A.S) (hn : v ≠ 0) :=
    (((h.bound (A.integrality hA.periodic hv) hn).2 (hf v hv hn)).resolve_right
      (fun he => hp.not_ge he.1)).2
  obtain ⟨a,hp,hg⟩ := h.axial one_ne_zero ha (hw _ hA.symmetric he)
    (fun v hv hn => by simp only [one_smul];exact hz v hv hn)
  exact ⟨h.attained.positive,law.first h.attained.lower,law.nonconstant h.attained,
    A.c 0,a,hp,fun x => (congrFun he x).symm.trans (hg x)⟩

theorem Family.vector_term (h : Family r s 0 m f R) (law : Law (even f) R D)
    (hp : vectorPrice n m s < halfPrice n m s) :
    TypeA.Leading D (minimum n r m s) (axesSum r f 1) := by
  have a : Weights r m s f R := ⟨h.toChart,h.short,h.middle.le,h.rows⟩
  exact a.vector_term law hp (fun _ hA _ => h.paired law.form.toSimple hA)

end
end PolarHeat.ClassicalType
