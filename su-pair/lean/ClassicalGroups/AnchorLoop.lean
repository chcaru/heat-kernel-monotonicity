/-
Changing a free loop in a group into a based one throughout a homotopy.
-/
import ClassicalGroups.RepairDet

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

structure Loop (n : ℕ) where
  f : I → SU n
  cont : Continuous f
  same : f 0 = f 1

namespace Loop

variable (a : SU n) (p : Loop n)

def based : Path a a where
  toFun t := a * ((p.f 0)⁻¹ * p.f t)
  continuous_toFun := continuous_const.mul (continuous_const.mul p.cont)
  source' := by simp
  target' := by rw [← p.same]; simp

theorem vary {q : Loop n} (F : I × I → SU n) (hc : Continuous F)
    (h0 : ∀ t, F (0,t) = p.f t) (h1 : ∀ t, F (1,t) = q.f t) (he : ∀ s, F (s,0) = F (s,1)) :
    (based a p).Homotopic (based a q) := by
  let g (z : I × I) := a * ((F (z.1,0))⁻¹ * F z)
  refine ⟨⟨⟨⟨g,by unfold g; fun_prop⟩,fun t => ?_,fun t => ?_⟩,?_⟩⟩
  · change a * ((F (0,0))⁻¹ * F (0,t)) = _
    rw [h0,h0];rfl
  · change a * ((F (1,0))⁻¹ * F (1,t)) = _
    rw [h1,h1];rfl
  intro s t ht
  change a * ((F (s,0))⁻¹ * F (s,t)) = a * ((p.f 0)⁻¹ * p.f t)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl
  · simp
  · rw [← he,← p.same];simp

def ofPath {a : SU n} (p : Path a a) : Loop n :=
  ⟨p,p.continuous,p.source.trans p.target.symm⟩

theorem based_path (γ : Path a a) : based a (ofPath γ) = γ := by
  apply Path.ext
  funext t
  change a * ((γ 0)⁻¹ * γ t) = γ t
  rw [γ.source,mul_inv_cancel_left]

theorem based_one (h : ∀ t, p.f t = 1) : based a p = Path.refl a := by
  apply Path.ext
  funext t
  change a * ((p.f 0)⁻¹ * p.f t) = a
  simp [h]

end Loop
end
end HeatKernel.FirstFoot.Cover
