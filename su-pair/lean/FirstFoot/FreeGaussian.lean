/-
The three Gaussian rows give the same algebraic minor at any reference exponent p+1.
-/
import FirstFoot.FreeThird

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {y t c : ℝ} {Y : Jets.Path m} {X : Jets.Path (m+1)} {Z : Jets.Path (m+2)}

def window (X : Jets.Path (m+1)) (Y : Jets.Path m) (Z : Jets.Path (m+2))
    (p : ℕ) (ht : 0 < t) (hi : Inside (slide p (X.X t)) c) : Pinning.Window m (m+1) (m+2) t :=
  ⟨slide p (X.X t),slide p (Y.X t),slide p (Z.X t),c,
    (X.row t ht).slide p,(Y.row t ht).slide p,(Z.row t ht).slide p,ht,hi,by omega⟩

theorem free_minor (p : ℕ) (ht : 0 < t) (hi : Inside (slide p (X.X t)) c)
    (hY : Mixed.Common Y) (hZ : Product Z m 2 (m+1) y)
    (A : Deformation (window X Y Z p ht hi).P)
    (ha : Turn (bank m (m+1) y 2) t (y+p) c A) :
    ∃ b, 0 < b ∧ (window X Y Z p ht hi).minor A.B b := by
  obtain ⟨u,hu,hH⟩ := hY.labels ht c p
  obtain ⟨v,hv,hV⟩ := (hZ.rays (τ := m) (.inr rfl)).labels ht c p
  have hp : Rapid (window X Y Z p ht hi).P :=
    rapid_smul (rapid_twist (rapid_bits ((X.row t ht).slide p) ht c)) _
  have hh : ∀ x, (bank m (m+1) y 2).trim.trim.eval t x =
      u*exp ((0+(p:ℝ)+1)*x)*value c (((Y.row t ht).slide p).bits ht c).mass x := by
    rw [strip_turn,strip_turn]
    exact hH
  exact balanced_identity (by push_cast; ring) ht ha hp (rapid_bits ((Y.row t ht).slide p) ht c)
    (rapid_bits ((Z.row t ht).slide p) ht c) hu hv hh hV

end Gaussian

end
end HeatKernel.FirstFoot
