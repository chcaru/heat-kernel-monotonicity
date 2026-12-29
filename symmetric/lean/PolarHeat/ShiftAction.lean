/-
The flat transvections form a representation on the entire compact space.
A central commutator equals one with an arbitrarily short second step.
-/
import PolarHeat.SmallShift

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [MetricSpace X] {S : Symmetries X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {a : X} {f : V → X}


namespace Transvection
variable (T : Transvection M)

lemma change_scale (x y : V) (n : ℕ) :
    ∃ z, T.defect x y = T.defect z (((1/2:ℝ)^n) • y) := by
  induction n with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+z,?_⟩
    rw [hz,T.move z,pow_succ',mul_smul]

lemma small {ε : ℝ} {y : V} (h : ∀ a, dist (T.shift y a) a < ε) (x : V) (a : X) :
    dist (T.defect x y a) a < 2*ε := by
  rw [← (T.shift y * T.shift x).dist_eq,← IsometryEquiv.mul_apply,T.swap]
  simp only [IsometryEquiv.mul_apply]
  have he := dist_triangle (T.shift x (T.shift y a)) (T.shift x a) (T.shift y (T.shift x a))
  rw [(T.shift x).dist_eq,dist_comm (T.shift x a)] at he
  linarith [h a,h (T.shift x a)]

variable [CompactSpace X]

theorem trivial (x y : V) : T.defect x y = 1 := by
  apply IsometryEquiv.ext
  intro a
  change T.defect x y a = a
  by_contra hn
  have hd := dist_pos.mpr hn
  have ht : Tendsto (fun n : ℕ => ((1/2:ℝ)^n) • y) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).smul_const y
  obtain ⟨n,hn⟩ := (ht.eventually (T.uniform (half_pos hd))).exists
  obtain ⟨z,he⟩ := T.change_scale x y n
  have hh := T.small hn z a
  rw [← he] at hh
  linarith

theorem commute (x y : V) : T.shift x * T.shift y = T.shift y * T.shift x := by
  simpa only [T.trivial,mul_one] using (T.swap x y).symm

theorem add (x y : V) : T.shift (x+y) = T.shift x * T.shift y := by
  let u := (1/2:ℝ) • x
  have h := T.triple u y
  rw [mul_assoc,T.commute y,← mul_assoc,T.twice,show u+u=x by unfold u;module] at h
  exact h.symm

end Transvection
end
end PolarHeat
