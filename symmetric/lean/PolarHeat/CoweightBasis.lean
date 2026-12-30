/-
Simple roots form a basis. Construct the fundamental coweights by metric duality.
-/
import PolarHeat.HighestRoot
import PolarHeat.PositiveHeights

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable [Fintype ι]

theorem independent (f : Dynkin.Frame R q) :
    LinearIndependent ℝ (fun i : Vertex R q => i.val) := by
  obtain ⟨d,_,hd⟩ := f.coefficients
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hn
  let t := d i / g i
  have he : ∑ j, (d j - t * g j) • j.val = q := by
    simp_rw [sub_smul,mul_smul]
    rw [sum_sub_distrib,← Finset.smul_sum,hg,smul_zero,sub_zero,hd]
  have hi := f.coeff (d := fun j => d j - t * g j) he i
  simp [t,hn] at hi

def basis (f : Dynkin.Frame R q) : Module.Basis (Vertex R q) ℝ V :=
  Module.Basis.mk (independent f) (by
    have he : Set.range (fun i : Vertex R q => i.val) = base R q := by ext; simp [Vertex]
    rw [he,f.span])

@[simp] lemma basis_apply (f : Dynkin.Frame R q) (i : Vertex R q) :
    basis f i = i.val := by simp [basis]

theorem coordinate (f : Dynkin.Frame R q) (hx : x ∈ cone R q) (i : Vertex R q) :
    ∃ n : ℕ, (basis f).coord i x = n := by
  classical
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | mem a ha =>
    let j : Vertex R q := ⟨a,ha⟩
    change ∃ n : ℕ, (basis f).coord i j.val = n
    rw [← basis_apply f j,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    split
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨n+m,by rw [map_add,hn,hm,Nat.cast_add]⟩
  | smul n a _ ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨n*m,by rw [map_nsmul,hm,nsmul_eq_mul,Nat.cast_mul]⟩

variable [FiniteDimensional ℝ V]

/-- Fundamental coweights, dual to the simple roots for the given metric. -/
def omega (f : Dynkin.Frame R q) (i : Vertex R q) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((basis f).coord i).toContinuousLinearMap

lemma omega_pair (f : Dynkin.Frame R q) (i : Vertex R q) (x : V) :
    ⟪omega f i,x⟫ = (basis f).coord i x := InnerProductSpace.toDual_symm_apply

lemma omega_simple (f : Dynkin.Frame R q) [DecidableEq (Vertex R q)] (i j : Vertex R q) :
    ⟪omega f i,j.val⟫ = if j = i then 1 else 0 := by
  rw [omega_pair,← basis_apply f j,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply]

end Alcove

end
end PolarHeat.Harmonic
