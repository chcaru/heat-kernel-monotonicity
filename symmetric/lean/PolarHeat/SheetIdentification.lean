/-
Sheet identification modulo any subgroup containing the coroots.
-/
import PolarHeat.JumpComposition
import PolarHeat.JumpCompact

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T} (h : M.Flat F)

open Set PolarQuotient Metric
variable [FiniteDimensional ℝ T] {r : ℝ} {a b c : M.Disk F r}

variable [CompactSpace X]

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

variable {Q : Submodule ℤ F} (lo : corootSpan (M.roots h) ≤ Q)

def sheetsRule (lo : corootSpan (M.roots h) ≤ Q) (r : ℝ) : (q.polarFrames h r).Rule where
  ok a b U := ∀ e : (q.polarFrames h r).Link a b U, q.jump h e ∈ Q
  self _ e := lo (q.jump_self h e)
  symm e k _ := by simpa using Q.sub_mem (lo (q.jump_inverse h e)) (k e)
  mul e f k l _ := by
    simpa using Q.add_mem (lo (q.jump_add h e f)) (Q.add_mem (k e) (l f))
  yes := q.jump_compact h r (· ∈ Q) _ (fun _ hz => hz.1)
    (fun _ _ _ e => ⟨fun hz => hz.2 e,fun hz => ⟨e,fun _ => hz⟩⟩)
  no := q.jump_compact h r (· ∉ Q) _ (fun _ hz => hz.1)
    (fun _ _ _ e => ⟨fun hz k => hz.2 fun _ => k,fun hn => ⟨e,fun k => hn (k e)⟩⟩)

theorem sheet_test (e : (q.polarFrames h r).Link a b U) :
    (q.sheetsRule h lo r).relation a b ↔ q.jump h e ∈ Q := by
  rw [(q.sheetsRule h lo r).test e]
  exact ⟨fun h => h e,fun h _ => h⟩

theorem parallel (hk : a.1 = b.1) (hp : b.2.val - a.2.val ∈ M.periods h) :
    (q.sheetsRule h lo r).relation a b ↔ b.2.val - a.2.val ∈ Q := by
  have he : q.display a = q.display b := by
    apply q.inj
    rw [display,display,q.pose_image,q.pose_image,hk,(M.period_diff h _ _).mp hp]
  have e : (q.polarFrames h r).Link a b 1 :=
    ⟨he,(q.polarFrames h r).N.one,1,((q.polarFrames h r).stab _).one,by
      change star a.1.val * 1 * b.1.val = 1
      rw [hk,mul_one,M.fullK.component.left b.1.2]⟩
  rw [q.sheet_test h lo e]
  have hi : q.jump h e = b.2.val - a.2.val := by
    apply Subtype.ext
    change M.action 1 b.2.val - (a.2.val:T) = _
    rw [M.action_one]
    rfl
  rw [hi]
end Orbit
end SymmetricPair
end
end PolarHeat
