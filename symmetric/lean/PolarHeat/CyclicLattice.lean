/-
Description of every intermediate lattice and a generator of its actual quotient.
-/
import PolarHeat.CyclicStride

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

def step (L : Submodule ℤ V) (x : V) : L := ⟨_, step_mem L x⟩

def pieces (e : Fin n → V) (L : Submodule ℤ V) := (coroots e).comap L.subtype

def index (e : Fin n → V) (L : Submodule ℤ V) := Nat.card (L ⧸ pieces e L)

omit [InnerProductSpace ℝ V] in
lemma classify (lo : coroots e ≤ L) (hi : L ≤ weights e) (i : Fin n) :
    z ∈ L ↔ ∃ a : ℤ, z - a • ((stride L (e i):ℤ) • e i) ∈ coroots e := by
  constructor
  · intro hz
    obtain ⟨b,hb⟩ := cyclic (hi hz) i
    have h := L.sub_mem hz (lo hb)
    rw [sub_sub_cancel] at h
    obtain ⟨a,ha⟩ := stride_dvd.mpr h
    exact ⟨a,by rw [← mul_smul,mul_comm,← ha];exact hb⟩
  rintro ⟨a,ha⟩
  simpa using L.add_mem (lo ha) (L.smul_mem a (step_mem L (e i)))

omit [InnerProductSpace ℝ V] in
theorem generates (lo : coroots e ≤ L) (hi : L ≤ weights e) (i : Fin n) :
    AddSubgroup.zmultiples ((pieces e L).mkQ (step L (e i))) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨u,rfl⟩ := (pieces e L).mkQ_surjective y
  obtain ⟨a,ha⟩ := (classify lo hi i).mp u.2
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨a,?_⟩
  rw [← map_zsmul]
  exact ((Submodule.Quotient.eq (pieces e L)).mpr ha).symm

end
end PolarHeat.TypeA
