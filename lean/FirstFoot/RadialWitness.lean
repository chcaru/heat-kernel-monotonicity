/-
Radial increase for the determinant and transfer to functions with the same interior values.
-/
import FirstFoot.RadialInterior

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {t : ℝ}

def Good (d : ℕ) (ht : 0 < t) (y : ℝ) : Prop :=
  0 < y ∧ y < 1/((d+1:ℕ):ℝ) ∧ y < 1 ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, minimal (s • lift d y)) ∧
    HasDerivAt (onRay d ht y)
      ((y-1/((d+1:ℕ):ℝ))*deriv (Mixed.profile (d+1) t) y) 1 ∧
    0 < deriv (onRay d ht y) 1 ∧
    ∀ b : ℝ, b < 1 → Test d t y b

theorem witnesses (hd : 2 ≤ d) (ht : 0 < t) (h : Mixed.spatial (d+1) t < 0) :
    ∀ᶠ y in 𝓝[<] (1/((d+1:ℕ):ℝ)), Good d ht y := by
  have hm : 2 ≤ d+1 := by omega
  have hh := SlopeLimit.rising hm ht h
  have hu := (Mixed.foot_open hm).2
  rw [Mixed.foot_eq] at hh hu
  filter_upwards [hh] with y hy
  have hl := hy.2.1.trans hu
  have ha := radial_derivative d ht hy.1 hl
  exact ⟨hy.1,hy.2.1,hl,fun s hs => minimal_path d hy.1.le hl.le hs.1 hs.2,
    ha,by rw [ha.deriv]; exact hy.2.2,fun _ hb => test ht hy.1 hl hy.2.2 hb⟩

/-- A dictionary only along the interior of the chosen radial family.
No equality or smoothness is needed at a wall. -/
def Agrees (d : ℕ) (t : ℝ) (H : Vec (d+2) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y s : ℝ, 0 < y → y < 1 → 0 < s → s < 1 →
    ∀ a, Represents d t y s a → H (s • lift d y) = C * offWall d t y s a

def Decreases (H : Vec (d+2) → ℝ) : Prop :=
  ∀ w, minimal w → AntitoneOn (fun s : ℝ => H (s • w)) (Set.Icc 0 1)

theorem fails {H : Vec (d+2) → ℝ} (hH : Agrees d t H)
    {ht : 0 < t} {y : ℝ} (hg : Good d ht y) : ¬ Decreases H := by
  obtain ⟨c,hc,h⟩ := hH
  obtain ⟨hy,_,hu,hM,_,_,hi⟩ := hg
  obtain ⟨u,v,_,h0,huv,hv,_,_,⟨a,ha,_⟩,⟨b,hb,_⟩,he⟩ := hi 0 zero_lt_one
  have h1 : minimal (lift d y) := by simpa using hM 1 (Set.right_mem_Icc.mpr zero_le_one)
  intro hD
  have hn : H (v • lift d y) ≤ H (u • lift d y) := hD _ h1 (a := u) (b := v)
    ⟨h0.le,(huv.trans hv).le⟩ ⟨(h0.trans huv).le,hv.le⟩ huv.le
  rw [h y v hy hu (h0.trans huv) hv b hb,h y u hy hu h0 (huv.trans hv) a ha] at hn
  exact (mul_lt_mul_of_pos_left (he a b ha hb).2 hc).not_ge hn

end Radial

end
end HeatKernel.FirstFoot
