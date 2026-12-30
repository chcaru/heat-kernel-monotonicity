/-
Derive the angular Jacobi field and the differential equation for a varying spherical exponential.
-/
import PolarHeat.SphericalTranslation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

variable {M} (g : M.Spherical D r)
include g

theorem Spherical.angular (hv : v ∈ D) (hn : ‖v‖ = r) (hw : w ∈ D)
    (ho : ⟪v,w⟫ = 0) (t : ℝ) :
    fderiv ℝ M.point (t • v) (t • w) =
      sin t • M.travel (t • v) (M.P w M.o) := by
  have hb : ⁅M.P v,⁅M.P v,M.P w⁆⁆ = (1:ℝ) • (-M.P w) := by
    rw [one_smul,g.tangent hv hn hw ho]
  have he := plane hb (by rw [Bracket.neg_right,one_smul]) (-t)
  rw [neg_neg,neg_mul,mul_one,cos_neg,sin_neg,neg_smul,smul_neg,neg_neg,
    ← M.inverse_flow (M.mem v) t,← M.travel_smul] at he
  have hu := DFunLike.congr_fun he M.o
  rw [mul_apply_eq_comp,mul_apply_eq_comp,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,(M.bracket_mem v w).2,smul_zero,zero_add] at hu
  have hi := congrArg (M.travel (t • v)) hu
  rw [← mul_apply_eq_comp (M.travel (t • v)) (star (M.travel (t • v))),
    (M.unitary (M.travel_mem _)).1,map_smul] at hi
  have ha : M.ad ⁅M.P v,M.P w⁆ (t • v) = t • w := by
    rw [map_smul]
    exact congrArg (t • ·) (g.transverse v hv hn w hw ho)
  rw [← ha,M.d_stabilizer (M.bracket_mem v w)]
  exact hi

theorem Spherical.d_move {a : T} {t b : ℝ}
    (hv : v ∈ D) (hn : ‖v‖ = r) (ha : a ∈ D) (ho : ⟪v,a⟫ = b*r^2)
    (hs : sin t ≠ 0) (hw : sin t • w = cos t • (a - b • v)) :
    fderiv ℝ M.point (t • v) (b • v + t • w) = M.P a (M.point (t • v)) := by
  have hd := D.sub_mem ha (D.smul_mem b hv)
  have hh : ⟪v,a-b • v⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,ho,sub_self]
  have hj : w ∈ D := (D.smul_mem_iff hs).mp (by rw [hw]; exact D.smul_mem _ hd)
  have hk : ⟪v,w⟫ = 0 := by
    apply mul_left_cancel₀ hs
    rw [← real_inner_smul_right,hw,real_inner_smul_right,hh,mul_zero,mul_zero]
  have hr : Commute (M.P (t • v)) (M.P (b • v)) := by
    rw [map_smul,map_smul]
    exact ((Commute.refl _).smul_left _).smul_right _
  have hi := g.translate hv hn hd hh t
  rw [← map_smul,← _root_.smul_apply,← map_smul,← hw,map_smul,
    _root_.smul_apply,map_smul] at hi
  rw [map_add,M.d_commuting hr,g.angular hv hn hj hk,← hi,point,
    show M.travel (t • v) (M.P (b • v) M.o) = M.P (b • v) (M.travel (t • v) M.o) from
      DFunLike.congr_fun (M.travel_commute hr).eq _,← _root_.add_apply,← map_add,add_sub_cancel]

end SymmetricPair
end
end PolarHeat
