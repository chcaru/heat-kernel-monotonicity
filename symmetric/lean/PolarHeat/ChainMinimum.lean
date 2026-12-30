/-
Compactness at bounded energy and fixed-endpoint minimization.
-/
import PolarHeat.TransvectionChain
import PolarHeat.RelativeIsotropy

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

variable {M} {D : Submodule ℝ T} {n j : ℕ} {x y : H} {e f r : ℝ}
namespace Chain

open Set Metric
variable [FiniteDimensional ℝ T]

theorem compact (M : SymmetricPair T H) (D : Submodule ℝ T) (n : ℕ) (hr : 0 ≤ r) :
    IsCompact {p : H × ℝ | M.Chain D n p.1 p.2 ∧ p.2 ≤ r} := by
  induction n with
  | zero =>
    convert isCompact_singleton (x := (M.o,(0:ℝ))) using 1
    ext ⟨x,e⟩
    simp [Chain,Prod.mk.injEq,and_assoc]
    rintro _ rfl
    exact hr
  | succ n ih =>
    let B := (D : Set T) ∩ closedBall 0 (Real.sqrt r)
    let W := {p : H × ℝ | M.Chain D n p.1 p.2 ∧ p.2 ≤ r}
    let C := fun z : T × H × ℝ => ‖z.1‖^2 + z.2.2
    let f := fun z : T × H × ℝ => (M.travel z.1 z.2.1,C z)
    have hb : IsCompact B :=
      (isCompact_closedBall ..).inter_left D.closed_of_finiteDimensional
    have hc : Continuous C := by unfold C; fun_prop
    have ht : Continuous M.travel := (MatrixFlow.smooth.comp M.P.contDiff).continuous
    have hf : Continuous f := by unfold f; fun_prop
    convert (((hb.prod ih).inter_right (isClosed_le hc continuous_const
      (g := fun _ => r))).image hf) using 1
    ext ⟨x,e⟩
    constructor
    · rintro ⟨h,he⟩
      change M.Chain D (n+1) x e at h
      change e ≤ r at he
      rw [Chain] at h
      obtain ⟨a,ha,y,f,hf,rfl,rfl⟩ := h
      have h₁ : a ∈ B := ⟨ha,by
        rw [mem_closedBall,dist_zero_right]
        exact Real.le_sqrt_of_sq_le (by linarith [hf.nonneg])⟩
      have h₂ : (y,f) ∈ W := ⟨hf,by change f ≤ r; linarith [sq_nonneg ‖a‖]⟩
      exact ⟨(a,y,f),⟨⟨h₁,h₂⟩,he⟩,rfl⟩
    · rintro ⟨⟨a,y,f⟩,⟨⟨⟨ha,-⟩,hf,-⟩,he⟩,hs⟩
      rw [← hs]
      exact ⟨Chain.prepend hf ha,he⟩

theorem minimize (h : M.Chain D n x e) :
    ∃ f ≤ e, M.Chain D n x f ∧ ∀ g, M.Chain D n x g → f ≤ g := by
  have hk := (compact M D n h.nonneg).inter_right
    (isClosed_eq continuous_fst (continuous_const (y := x)))
  obtain ⟨⟨y,f⟩,⟨⟨hf,he⟩,hy⟩,hm⟩ := hk.exists_isMinOn
    ⟨(x,e),⟨h,le_rfl⟩,rfl⟩ continuous_snd.continuousOn
  change y = x at hy
  subst y
  refine ⟨f,he,hf,fun g hg => ?_⟩
  rcases le_total g e with hl|hl
  · exact hm (a := (x,g)) ⟨⟨hg,hl⟩,rfl⟩
  exact le_trans he hl

end Chain

end SymmetricPair
end
end PolarHeat
