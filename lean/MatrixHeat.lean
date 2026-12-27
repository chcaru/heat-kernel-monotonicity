/-
The Haar-probability heat kernel on SU(n), for the negative-trace metric.
Existence and uniqueness require no character, wrapping, symmetry or
geometric heat kernel hypothesis. In every degree at least four and
at each positive time there is a common rising arc for every pole,
parametrized by distance. See KernelStatement.lean for expanded statements.
-/
import FirstFoot
import MatrixHeat.Lengths
import MatrixHeat.Joint

open Finset MeasureTheory Real
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl Geometric

variable {n : ℕ} {t : ℝ}

/-- A translated exponential is an isometric copy of an interval.
The last open portion has strictly positive heat derivative. -/
def Rise (K : SU n → SU n → ℝ) : Prop :=
  ∃ (X : Mat n) (h : PathInGroup X), Tangent X ∧ Shortest X ∧ Minimizing X ∧
    0 < cost X ∧ ∃ b ∈ Set.Ioo (0:ℝ) (√(cost X)), ∀ a : SU n,
      let γ := arc a X h
      let k := fun r => K a (γ r)
      γ 0 = a ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ √(cost X) → distance (γ r) (γ s) = s-r) ∧
      (∀ r ∈ Set.Ioo b (√(cost X)), 0 < deriv k r) ∧ StrictMonoOn k (Set.Ioo b (√(cost X)))

theorem rise (hn : 4 ≤ n) (ht : 0 < t) : Rise (n := n) (heat t) := by
  obtain ⟨X,hX,h1,h2,_,_,_,hl,hp,hm,b,hb,hd,hi⟩ := spectral_rise hn ht
  let R := √(cost X)
  have hR : 0 < R := Real.sqrt_pos_of_pos hp
  have hs (r : ℝ) (hr : r ∈ Set.Ioo (b*R) R) : r/R ∈ Set.Ioo b 1 :=
    ⟨(lt_div_iff₀ hR).mpr hr.1,(div_lt_one hR).mpr hr.2⟩
  refine ⟨X,hX,⟨h1,h2⟩,hl,hm,hp,b*R,⟨mul_pos hb.1 hR,
    mul_lt_of_lt_one_left hR hb.2⟩,fun a => ⟨arc_start _ _,?_,?_,?_⟩⟩
  · exact fun _ _ hr hrs hs => arc_distance a hX hm hp hr hrs hs
  · intro r hr
    have hp' := hd _ (hs r hr)
    have ha := (differentiableAt_of_deriv_ne_zero hp'.ne').hasDerivAt.comp r
      ((hasDerivAt_id' r).div_const R)
    simp only [heat,arc,inv_mul_cancel_left]
    exact ha.deriv.trans_gt (mul_pos hp' (div_pos one_pos hR))
  intro r hr s hs' hrs
  simp only [heat,arc,inv_mul_cancel_left]
  exact hi (hs r hr) (hs s hs') (div_lt_div_of_pos_right hrs hR)

/-- Any classical two-point fundamental solution has the rise. -/
theorem obstruction (hn : 4 ≤ n) (ht : 0 < t)
    {ι : Type} [Fintype ι] {B : ι → Mat n} {h : Frame B}
    {K : ℝ → SU n → SU n → ℝ}
    (hk : ∀ a, From (by omega : 0 < n) h a (fun s => K s a)) : Rise (K t) := by
  rw [show K t = heat t from funext fun a => (hk a).unique ht]
  exact rise hn ht

/-- A kernel exists, solves the heat equation for every Parseval frame
and is uniquely determined at every positive time, in any one frame. -/
theorem main (hn : 4 ≤ n) :
    ∃ K : ℝ → SU n → SU n → ℝ,
    (∀ (ι : Type) [Fintype ι] (B : ι → Mat n) (h : Frame B) (a : SU n),
      From (by omega : 0 < n) h a (fun t => K t a) ∧
      ∀ F, From (by omega : 0 < n) h a F → ∀ t, 0 < t → F t = K t a) ∧
    ∀ t, 0 < t →
      (∀ a x, 0 < K t a x ∧ K t a x = K t x a) ∧
      (∀ a, (∫ x, K t a x ∂haar (by omega : 0 < n)) = 1) ∧
      (∀ s, 0 < s → ∀ a b, (∫ x, K s a x * K t x b ∂haar (by omega : 0 < n)) = K (s+t) a b) ∧
      Rise (K t) := by
  have h : 0 < n := by omega
  exact ⟨heat,fun _ _ _ hf a => ⟨heat_from h hf a,fun _ hk _ ht => hk.unique ht⟩,
    fun _ ht => ⟨fun a x => ⟨heat_pos h ht a x,heat_symm h ht a x⟩,heat_mass h ht,
      fun _ hs => heat_convolution h hs ht,rise hn ht⟩⟩

end
end HeatKernel.FirstFoot.MatrixHeat
