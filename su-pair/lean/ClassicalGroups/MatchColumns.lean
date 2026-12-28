/-
Surjectivity by rotations fixing successively longer initial frames.
-/
import ClassicalGroups.MirrorPair

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

def Fixed (g : Ortho) (k : ℕ) := ∀ i : Fin 6, i.val < k → g.val (std i) = std i

theorem real_image (g : Ortho) (i : Fin 6) : T (g.val (std i)) = g.val (std i) :=
  (g.property.1 _).symm.trans (congrArg _ (std_fixed i))

theorem next (g : Ortho) (k : Fin 6) (hk : k.val < 5) (hg : Fixed g k) :
    ∃ U, Fixed (project U * g) (k.val + 1) := by
  by_cases he : g.val (std k) = std k
  · refine ⟨1,?_⟩
    rw [map_one,one_mul]
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h|h
    · rwa [Fin.ext h]
    exact hg i h
  let u := g.val (std k)
  let v := std k
  let w := std 5
  have hu : T u = u := real_image g k
  have hv : T v = v := std_fixed k
  have hw : T w = w := std_fixed 5
  have h1 := scaled_unit hw (std.orthonormal.ne_zero 5)
  have h2 := scaled_unit (fixed_sub hu hv) (sub_ne_zero.mpr he)
  refine ⟨rootSU h1 * (rootSU h2)⁻¹,fun i hi => ?_⟩
  change action (rootSU h1 * (rootSU h2)⁻¹) (g.val (std i)) = std i
  rw [two_mirrors h1 h2 (real_image g i)]
  have ht : ⟪w,std i⟫_ℂ = 0 := by
    have h : (5:Fin 6) ≠ i := by intro h;subst i;change 5 < _ at hi;omega
    exact (std_inner ..).trans (if_neg h)
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hi|hi
  · have : i = k := Fin.ext hi
    subst i
    change mirror (scaled w) (mirror (scaled (u-v)) u) = v
    rw [exchange hu hv (g.val.inner_map_map (std k) (std k)) he]
    exact scaled_fix ht
  have hki : k ≠ i := (show i < k from hi).ne'
  have ha : ⟪u,std i⟫_ℂ = 0 := by
    calc
      _ = ⟪u,g.val (std i)⟫_ℂ := by rw [hg i hi]
      _ = 0 := by rw [show u = g.val (std k) from rfl,g.val.inner_map_map,std_inner,if_neg hki]
  have hb : ⟪u-v,std i⟫_ℂ = 0 := by
    dsimp only [v]
    rw [inner_sub_left,ha,std_inner,if_neg hki,sub_zero]
  rw [hg i hi,scaled_fix hb,scaled_fix ht]

theorem initial (g : Ortho) (k : ℕ) (hk : k ≤ 5) : ∃ U, Fixed (project U * g) k := by
  induction k with
  | zero => exact ⟨1,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨U,hu⟩ := ih (by omega)
    obtain ⟨V,hv⟩ := next (project U * g) ⟨k,by omega⟩ hk hu
    refine ⟨V*U,?_⟩
    rw [map_mul,mul_assoc];exact hv
end
end HeatKernel.FirstFoot.Cover
