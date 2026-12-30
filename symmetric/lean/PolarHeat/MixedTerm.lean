/-
The first nonconstant heat layer on full and high-rank half-spin quotients.
-/
import PolarHeat.MixedWave
import PolarHeat.VectorTerm
import PolarHeat.ExtensionMinimum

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

theorem Family.mixed_term [DiscreteTopology L] [IsZLattice ℝ L]
    (h : Family r s l m f R) (hn : 2 ≤ n) (law : Law L R D)
    (ha : Attained L R (mixedCost n r s l m))
    (hc : ∀ x, integerOn L x → x ≠ 0 → energy R x = mixedCost n r s l m → Middle f x) :
    TypeA.Leading D (mixedCost n r s l m) (mixedSum r f) := by
  obtain ⟨A,hA,he,hw,hf⟩ := law.first_packet ha
  obtain ⟨a,hp,hg⟩ := h.mixed_packet hn hw (h.paired law.form.toSimple hA.symmetric)
    (fun v hv hn => hc _ (A.integrality hA.periodic hv) hn (hf v hv hn))
  exact ⟨ha.positive,law.first ha.lower,law.nonconstant ha,
    A.c 0,a,hp,fun x => (congrFun he x).symm.trans (hg x)⟩

theorem Family.full_term [DiscreteTopology (half f)] [IsZLattice ℝ (half f)]
    (h : Family r s l m f R) (hn : 2 ≤ n) (law : Law (half f) R D) :
    TypeA.Leading D (mixedCost n r s l m) (mixedSum r f) :=
  h.mixed_term hn law (h.dispersion.mid_attained h.rank)
    fun _ hv hn => (h.dispersion.mid_bound hv hn).2.mp

theorem Family.ext_term [DiscreteTopology (extension f)] [IsZLattice ℝ (extension f)]
    (h : Family r 0 0 m f R) (hn : 7 ≤ n) (law : Law (extension f) R D) :
    TypeA.Leading D (mixedCost n r 0 0 m) (mixedSum r f) := by
  obtain ⟨ha,hb⟩ := h.dispersion.ext_mixed hn h.middle
  exact h.mixed_term (by omega) law ha fun _ hv hn => (hb _ hv hn).mp

end
end PolarHeat.ClassicalType
