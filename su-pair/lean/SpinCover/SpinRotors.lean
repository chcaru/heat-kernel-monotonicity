/-
Pairs of real line reflections and their lifts by even Clifford products.
-/
import SpinCover.SpinProduct

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {u v x : Plane n}

def products (n : ℕ) : Subgroup (Blades n) :=
  Subgroup.closure {a | ∃ u v : Plane n, UnitVector u ∧ UnitVector v ∧ rep a = gamma u * gamma v}

def pairBase (hu : UnitVector u) (hv : UnitVector v) : Base n :=
  ⟨mirror u * mirror v,fun x => by
    rw [motion_mul,hv.real_mirror,hu.real_mirror,motion_mul], by
      rw [Polar.det_mul,hu.det,hv.det,← mul_pow,neg_mul_neg,one_mul,one_pow]⟩

def rotor (hn : 0 < n) (hu : UnitVector u) (hv : UnitVector v) : GroupEl n :=
  let a := (two_action hn hu hv).choose
  have ha : rep a = gamma u * gamma v := (two_action hn hu hv).choose_spec
  ⟨(pairBase hu hv,a),by
    constructor
    · intro i
      change rep a * R i = R i * rep a
      rw [ha,mul_assoc,gamma_R,← mul_assoc,gamma_R,mul_assoc]
    intro x
    change rep a * gamma x = gamma (mirror u (mirror v x)) * rep a
    rw [ha,mul_assoc,hv.conj,← mul_assoc,hu.conj,mul_assoc]⟩

theorem cover_rotor (hn : 0 < n) (hu : UnitVector u) (hv : UnitVector v) (x : Plane n) :
    rep (cover (rotor hn hu hv)) x = mirror u (mirror v x) := rfl

theorem blade_rotor (hn : 0 < n) (hu : UnitVector u) (hv : UnitVector v) :
    rep (blade (rotor hn hu hv)) = gamma u * gamma v := (two_action hn hu hv).choose_spec

theorem member (hn : 0 < n) (hu : UnitVector u) (hv : UnitVector v) :
    blade (rotor hn hu hv) ∈ products n :=
  Subgroup.subset_closure ⟨u,v,hu,hv,blade_rotor ..⟩

theorem deck_member (hn : 0 < n) {z : GroupEl n} (hz : Deck z) :
    blade z ∈ products n := by
  let a := e (⟨0,hn⟩ : Fin n)
  have h : UnitVector a := at_e _
  have hh : UnitVector (-a) := by
    refine ⟨?_,by rw [norm_neg,h.length]⟩
    rw [← neg_one_smul ℂ a,(realForm n).smul,h.fixed,map_neg,map_one]
  exact Subgroup.subset_closure ⟨a,-a,h,hh,by rw [hz.2,map_neg,mul_neg,h.sq]⟩
end
end HeatKernel.Spin
