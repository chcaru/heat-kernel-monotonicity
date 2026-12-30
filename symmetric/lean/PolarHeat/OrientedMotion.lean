/-
Along any paired motion starting from the identity the orientation sign remains positive.
-/
import PolarHeat.OrientedWordSign

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {D : CartanMatrix.System T G} {o : D.Orientation}

variable {M} [FiniteDimensional ℝ T] {X : Type} [MetricSpace X] [CompactSpace X]
    (q : M.Orbit X)

namespace MatchedPeriods
variable (d : M.MatchedPeriods F o)
include d

include q in
theorem motion (A : ℝ → Op H) (C : ℝ → Op G) (ha : Continuous A) (hc : Continuous C)
    (hs : ∀ t, A t ∈ M.G) (h : ∀ t, M.system.Paired D (A t) (C t))
    (ha₀ : A 0 = 1) (hc₀ : C 0 = 1) (t : ℝ) (hv : M.point v = A t M.o) :
    o.Same (D.shift v) (C t) := by
  obtain ⟨B,hB,hp⟩ := q.compact_choices
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let p := fun x : B => M.point x
  let a := fun s => A s M.o
  let f := fun s (x : B) => o.sign (star (D.shift x) * C s)
  have hf : Continuous (Function.uncurry f) :=
    o.continuous.comp ((D.shift_continuous.comp continuous_snd.subtype_val).star.mul
      (hc.comp continuous_fst))
  have hu (s) : ∃ x, p x = a s := by
    obtain ⟨x,hx,he⟩ := hp _ (hs s)
    exact ⟨⟨_,hx⟩,he⟩
  have hg (s x) (hx : p x = a s) : f s x = 1 ∨ f s x = -1 :=
    o.signs (D.shift_mem _) (h s).right
      (M.same_mirror d.triples d.rigid (M.travel_mem _) (hs s) (d.triples.moves x) (h s) hx)
  refine ⟨D.shift_mem v,(h t).right,
    M.same_mirror d.triples d.rigid (M.travel_mem _) (hs t) (d.triples.moves v) (h t) hv,?_⟩
  obtain ⟨w,hw⟩ := hu t
  rw [d.sign_independent (hs t) (h t) hv (show M.point w = A t M.o from hw)]
  refine positive_fibres ((M.point_continuous).comp continuous_subtype_val)
    (ha.clm_apply continuous_const) hf hu hg
    (fun s x y hx hy => d.sign_independent (hs s) (h s) (v := x.val) (w := y.val) hx hy)
    ?_ t w hw
  obtain ⟨x,hx⟩ := hu 0
  have he : M.point x = M.o := by change M.point x = A 0 M.o at hx;simpa [ha₀] using hx
  exact ⟨0,x,hx,by unfold f;rw [hc₀];exact (d.pole.mp he).symm.positive⟩

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
