/-
From the directional Hessian test to strict local minimality in the full group topology.
-/
import SpinCover.SpinSphere

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem second_strict {f u v : ℝ → ℝ} (df : ∀ s, HasDerivAt f (u s) s)
    (du : ∀ s, HasDerivAt u (v s) s) (h : u 0 = 0)
    (ht : 0 < t) (hp : ∀ s ∈ Set.Ioo 0 t, 0 < v s) : f 0 < f t := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f u ht
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope u v hr.1
    (fun x _ => (du x).continuousAt.continuousWithinAt) (fun x _ => du x)
  rw [h,sub_zero,sub_zero,eq_div_iff hr.1.ne'] at hs'
  have hu : 0 < u r := hs' ▸ mul_pos (hp s ⟨hs.1,hs.2.trans hr.2⟩) hr.1
  rw [sub_zero,eq_div_iff ht.ne'] at he
  exact sub_pos.mp (he ▸ mul_pos hu ht)

def StrictMinimum (f : Space n) (g : GroupEl n) :=
  ∀ᶠ x in 𝓝 g, x ≠ g → f g < f x

theorem Jets.strict (J : Jets f) (hn : 0 < n) (he : Even n) (h : Twice f)
    (hc : ∀ X, field X f g = 0) (hp : ∀ X, X ≠ 0 → 0 < field X (field X f) g) :
    StrictMinimum f g := by
  obtain ⟨δ,hδ,hr⟩ := J.sphere hp
  obtain ⟨U,h0,hu,heq⟩ := patch hn he g
  have ht : ∀ᶠ x in 𝓝 g, ‖U x‖ < δ := hu.norm.eventually (gt_mem_nhds (by simpa [h0] using hδ))
  filter_upwards [ht,heq] with x hx he
  intro hne
  have hnz : U x ≠ 0 := by
    intro h'
    rw [h',stationary_move,mul_one] at he
    exact hne he.symm
  let X := ‖U x‖⁻¹ • U x
  have hX : ‖X‖ = 1 := by
    rw [show X = ‖U x‖⁻¹ • U x from rfl,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  have hy : move X ‖U x‖ = move (U x) 1 := by
    rw [← move_rescale,show ‖U x‖ • X = U x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hnz) _]
  have hk := second_strict ((h X).1 g) ((h X).2 X g)
    (by rw [move_zero,mul_one,hc]) (norm_pos_iff.mpr hnz)
    (fun s hs => hr s ⟨hs.1,hs.2.trans hx⟩ X hX)
  rwa [move_zero,mul_one,hy,he] at hk

theorem Fundamental.strict (p : Fundamental a u) (hn : 6 ≤ n) (he : Even n) (ht : 0 < t)
    (hg : rep (cover g) = -1) : StrictMinimum (u t) g := by
  obtain ⟨J⟩ := p.jet (by omega) he ht
  exact J.strict (by omega) he (p.regular t ht) (p.critical hn he ht hg)
    (p.positive_definite hn he ht hg)
end
end HeatKernel.Spin
