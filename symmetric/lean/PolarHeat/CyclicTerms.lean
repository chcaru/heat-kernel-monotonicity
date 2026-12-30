/-
Identification of the actual first nonconstant heat layer at each quotient degree.
-/
import PolarHeat.SinglePacket
import PolarHeat.PairPacket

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

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology L] [IsZLattice ℝ L]

def Leading (D : Spectrum V τ) (ρ : ℝ) (f : V → ℝ) :=
  0 < ρ ∧ D.First (rate ρ) ∧ (¬∀ x, D.layer (rate ρ) x = D.layer (rate ρ) 0) ∧
    ∃ b a : ℝ, 0 < a ∧ ∀ x, D.layer (rate ρ) x = b + a * f x

theorem Weights.single_term (h : Weights r m e R)
    (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (law : Law L R D) (hs : SmallDegree n (index e L))
    (hw : ∀ i j t, 0 < t → ∀ x, D.profile t (Harmonic.reflect (root r e i j) x) = D.profile t x) :
    Leading D (single n r m (index e L)) (fun x => (elementary r e (index e L) x).re) := by
  have a := h.low_attained lo hi hs
  obtain ⟨A,hA,he,ha,hf⟩ := law.first_packet a
  have hy (i j) : A.Symmetry (Harmonic.reflect (root r e i j)) := by
    intro x
    rw [he]
    exact D.layer_symmetry (hw i j) _ _
  obtain ⟨hp,hn⟩ := hs.shift h.rank
  obtain ⟨c,hc,hg⟩ := h.single_packet hy hp hn ha fun v hv hz =>
    (h.low lo hi hs (A.integrality hA.periodic hv) hz).2 (hf v hv hz)
  exact ⟨a.positive,law.first a.lower,law.nonconstant a,A.c 0,c,hc,
    fun x => (congrFun he x).symm.trans (hg x)⟩

theorem Weights.pair_term (h : Weights r m e R)
    (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (law : Law L R D) (hs : LargeDegree n (index e L)) (hm : 0 < m) :
    Leading D (highest n r m) (fun x => ‖elementary r e 1 x‖^2) := by
  have a := h.high_attained lo hi hs hm
  obtain ⟨A,hA,he,ha,hf⟩ := law.first_packet a
  have H : Family r m e R := ⟨h.toFrame,hm,h.roots⟩
  obtain ⟨c,hc,hg⟩ := h.pair_packet (H.packet law.form.toSimple hA.symmetric) ha fun v hv hz =>
    (h.high lo hi hs hm (A.integrality hA.periodic hv) hz).2 (hf v hv hz)
  refine ⟨a.positive,law.first a.lower,law.nonconstant a,A.c 0-c*n,c,hc,fun x => ?_⟩
  rw [← he,hg]
  ring

end
end PolarHeat.TypeA
