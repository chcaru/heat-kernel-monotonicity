/-
Moving the point of reflection along a path lifts one pointed reflection to every point.
-/
import PolarHeat.LiftedIsometry
import Mathlib.Topology.Homotopy.Lifting

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open scoped unitInterval

theorem move_reflection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] {p : Y → X} (c : IsCoveringMap p)
    (S : X → X → X) (hs : Continuous (Function.uncurry S))
    (hfix : ∀ x, S x x = x) (hinv : ∀ x, Function.Involutive (S x))
    {a : Y} {f : Y → Y} (hf : Continuous f) (ha : f a = a)
    (he : ∀ b, p (f b) = S (p a) (p b)) (y : Y) :
    ∃ g : Y ≃ₜ Y, g y = y ∧ Function.Involutive g ∧ ∀ z, p (g z) = S (p y) (p z) := by
  let γ := PathConnectedSpace.somePath a y
  let H : C(I × Y, X) := ⟨fun z => S (p (γ z.1)) (p z.2),
    hs.comp ((c.continuous.comp (γ.continuous.comp continuous_fst)).prodMk
      (c.continuous.comp continuous_snd))⟩
  let g₀ : C(Y,Y) := ⟨f,hf⟩
  have e : ∀ b, H (0,b) = p (g₀ b) := fun b => by
    change S (p (γ 0)) (p b) = p (f b)
    rw [γ.source,he]
  let G := c.liftHomotopy H g₀ e
  have hG (t : I) (b : Y) : p (G (t,b)) = S (p (γ t)) (p b) :=
    congrFun (c.liftHomotopy_lifts H g₀ e) (t,b)
  have hx : (fun t => G (t,γ t)) = γ := by
    apply c.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk γ.continuous))
      γ.continuous _ 0
    · exact (c.liftHomotopy_zero H g₀ e _).trans (by change f (γ 0) = _;rw [γ.source,ha])
    exact funext fun t => (hG t _).trans (hfix _)
  let g := fun b => G (1,b)
  have hc : Continuous g := G.continuous.comp (continuous_const.prodMk continuous_id)
  have hg : g y = y := by simpa only [γ.target,g] using congrFun hx 1
  have hh (b) : p (g b) = S (p y) (p b) := by simpa only [γ.target,g] using hG 1 b
  have hi : g ∘ g = id := c.eq_of_comp_eq (hc.comp hc) continuous_id
    (funext fun b => by simp only [Function.comp_apply,id_eq,hh,hinv _ _])
    y (by simp [hg])
  have hv : Function.Involutive g := fun b => congrFun hi b
  exact ⟨⟨⟨g,g,hv,hv⟩,hc,hc⟩,hg,hv,hh⟩
end
end PolarHeat.Riemann
