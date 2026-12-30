/-
Contract arbitrary based loops by projecting the compact space of path prefixes and endpoint representatives.
-/
import PolarHeat.PathPrefixes

open Filter Topology Set Function
open scoped Topology unitInterval

namespace PolarHeat
noncomputable section

variable {X : Type} [MetricSpace X] {Z : Type} [TopologicalSpace Z] {x y : X}

namespace SmallMotion

variable (m : SmallMotion X)
include m

variable [CompactSpace Z] {e : Z → X}

theorem contract (he : Continuous e) (onto : Surjective e) (a : ∀ z, Path x (e z))
    (ha : Continuous (fun z : Z × I => a z.1 z.2))
    (hs : ∀ v w (h : e v = e w), (a v).Homotopic ((a w).cast rfl h))
    (v : Z) (hv : e v = x) (hz : ∀ t, a v t = x) (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  let S : Set (I × Z) := {u | e u.2 = p u.1}
  haveI : CompactSpace S :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (he.comp continuous_snd) (p.continuous.comp continuous_fst)).isCompact
  let f : S → I := fun u => u.val.1
  let g : S → Z := fun u => u.val.2
  have hf : Continuous f := continuous_subtype_val.fst
  have hg : Continuous g := continuous_subtype_val.snd
  have hq : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf fun t => by
    obtain ⟨z,h⟩ := onto (p t)
    exact ⟨⟨(t,z),h⟩,rfl⟩
  let b : ∀ u : S, Path x (p (f u)) := fun u => (a (g u)).cast rfl (Eq.symm u.2)
  have hc := m.clopen (fun u => prefixPath p (f u)) b
    ((prefix_cont p).comp ((hf.comp continuous_fst).prodMk continuous_snd))
    (ha.comp ((hg.comp continuous_fst).prodMk continuous_snd))
  let u₀ : S := ⟨(0,v),hv.trans p.source.symm⟩
  let u₁ : S := ⟨(1,v),hv.trans p.target.symm⟩
  have hd : (prefixPath p 0).Homotopic (b u₀) := by
    rw [prefix_zero,show b u₀ = (Path.refl x).cast rfl p.source from
      Path.ext (funext hz)]
  have hi := constant_over hq hc (fun z h w hw => by
    have h' : e (g z) = e (g w) :=
      z.2.trans ((congrArg p hw.symm).trans (Eq.symm w.2))
    have ht := (hs _ _ h').pathCast rfl (show p (f z) = e (g z) from Eq.symm z.2)
    change (prefixPath p (f z)).Homotopic (b z) at h
    suffices ∀ t, t = f z → ∀ r : p t = e (g w),
        (prefixPath p t).Homotopic ((a (g w)).cast rfl r) from this _ hw (Eq.symm w.2)
    rintro _ rfl r
    exact h.trans ht) ⟨u₀,hd⟩ u₁
  change (prefixPath p 1).Homotopic (b u₁) at hi
  rw [prefix_one,show b u₁ = (Path.refl x).cast rfl p.target from Path.ext (funext hz)] at hi
  exact hi.pathCast rfl p.target.symm

end SmallMotion
end
end PolarHeat
