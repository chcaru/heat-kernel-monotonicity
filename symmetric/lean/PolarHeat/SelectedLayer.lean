/-
Identification of the actual rank-six term before conversion to products.
-/
import PolarHeat.SpinEquality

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

open scoped Classical

def paritySet (n : ℕ) := (univ : Finset (Finset (Fin (n+1)))).filter selected

def spinSum (r : ℝ) (f : Fin (n+1) → V) (x : V) :=
  ∑ p ∈ paritySet n,Harmonic.wave (signedSpin r f p) x

omit [FiniteDimensional ℝ V] in
lemma Chart.spin_packet (h : Chart r f)
    (ha : activePacket A) (hp : Paired f A)
    (hs : supportedAway A (fun x => ∃ p, selected p ∧ x = signedSpin r f p)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * spinSum r f x := by
  let T := (paritySet n).image (signedSpin r f)
  have hm (x) : x ∈ T ↔ ∃ p, selected p ∧ x = signedSpin r f p := by
    simp [T,paritySet,eq_comm]
  have ht : (0:V) ∉ T := by
    intro he
    obtain ⟨p,_,hh⟩ := (hm 0).mp he
    exact h.signed_nonzero p hh.symm
  have hc : ∀ v ∈ T, ∀ u ∈ T, A.c v = A.c u := by
    intro v hv u hu
    obtain ⟨p,hp',rfl⟩ := (hm v).mp hv
    obtain ⟨q,hq',rfl⟩ := (hm u).mp hu
    exact h.spin_equal hp hp' hq'
  obtain ⟨a,hh,he⟩ := A.orbit_sum ha (fun x hx hn => (hm x).mpr (hs _ hx hn)) ht hc
  exact ⟨a,hh,fun x => by rw [he,show T = _ from rfl,sum_image h.signed_inj.injOn,spinSum]⟩

theorem Family.six_term {g : Fin (5+1) → V} [DiscreteTopology (extension g)]
    [IsZLattice ℝ (extension g)] (h : Family r 0 0 m g R) (law : Law (extension g) R D) :
    TypeA.Leading D (halfCost 5 r 0 0 m) (spinSum r g) := by
  obtain ⟨ha,hb⟩ := h.dispersion.ext_half (by decide) (six_cost h.positive h.middle)
  obtain ⟨B,hB,he,hw,hf⟩ := law.first_packet ha
  obtain ⟨a,hp,hg⟩ := h.spin_packet hw (h.paired law.form.toSimple hB.symmetric)
    (fun v hv hn => (hb _ (B.integrality hB.periodic hv) hn).mp (hf v hv hn))
  exact ⟨ha.positive,law.first ha.lower,law.nonconstant ha,
    B.c 0,a,hp,fun x => (congrFun he x).symm.trans (hg x)⟩

end
end PolarHeat.ClassicalType
