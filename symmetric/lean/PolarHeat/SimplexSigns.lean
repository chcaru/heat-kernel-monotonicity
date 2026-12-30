/-
Signs of the logarithmic Hessian on open ordered simplices, with a unit-length-list version.
-/
import PolarHeat.LogPolarMatrix
import PolarHeat.RadialModel

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {r : ℕ} {f : Fin (r+1) → V}

structure JacobianSigns (f : Fin (r+1) → V) (J : V → ℝ) : Prop where
  positive : ∀ x, InteriorPoint (panels f) x → 0 < J x
  smooth : ∀ x, InteriorPoint (panels f) x → ContDiffAt ℝ ∞ (log ∘ J) x
  concave : ∀ x, InteriorPoint (panels f) x → ∀ v, second (log ∘ J) x v v ≤ 0
  mixed : ∀ x, InteriorPoint (panels f) x → ∀ i j, i ≠ j →
    0 ≤ second (log ∘ J) x (f i) (f j)

theorem panel_signs (d : PanelTests f L R) (hp : ∀ i, 0 < (R i).m) (hn : Natural R n) :
    JacobianSigns f (jac R n) := by
  have he (x : V) (hx : InteriorPoint (panels f) x) : Free R x := by
    intro i hi
    have h : (R i).m * bad x (R i).a ≤ mass R (bad x) := single_le_sum
      (f := fun j => (R j).m * bad x (R j).a)
      (fun j _ => mul_nonneg (R j).nonneg (by unfold bad; split <;> norm_num)) (mem_univ i)
    have hz : bad x (R i).a = 1 := if_pos hi
    rw [hz,mul_one,d.free x hx] at h
    exact (hp i).not_ge h
  refine ⟨fun x hx => jac_pos n (he x hx),fun x hx => log_smooth hn (he x hx),
    fun x hx => log_concave hn (he x hx),?_⟩
  intro x hx i j hij
  rw [log_mixed hn (he x hx)]
  exact mul_nonneg (sq_nonneg _) (d.mixed x hx i j hij)

def units (a : ι → V) (i : ι) : Factor V := ⟨a i,1,one_pos.le⟩

def unitJac (a : ι → V) (x : V) := ∏ i, |sin (π * ⟪a i,x⟫)|

theorem panel_units (a : ι → V) (d : PanelTests f L (units a)) :
    JacobianSigns f (unitJac a) := by
  have he : unitJac a = jac (units a) (fun _ => 1) := by
    funext x
    simp only [unitJac,jac,units,Factor.phase,pow_one]
  rw [he]
  exact panel_signs d (fun _ => one_pos) (fun _ => Nat.cast_one (R := ℝ))

end
end PolarHeat.Harmonic
