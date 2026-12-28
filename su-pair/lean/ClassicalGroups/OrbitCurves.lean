/-
Velocities of stationary curves lie in the nullspace. Unit conjugation gives orbit curves.
-/
import ClassicalGroups.TraceSplit

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


open MetricHeat

def Velocity (A : Set (Mat n)) (X Y : Mat n) : Prop :=
  ∃ f : ℝ → Mat n, f 0 = X ∧ HasDerivAt f Y 0 ∧ ∀ᶠ s in 𝓝 0, f s ∈ A

theorem Velocity.mono {A B : Set (Mat n)} (h : Velocity A X Y) (e : A ⊆ B) : Velocity B X Y := by
  obtain ⟨f,hf,hd,hs⟩ := h
  exact ⟨f,hf,hd,hs.mono fun _ h => e h⟩

theorem Velocity.tangent {A : Set (Mat n)} (h : Velocity A X Y) (e : ∀ Z ∈ A, Tangent Z) :
    Tangent Y := by
  obtain ⟨f,_,hd,hs⟩ := h
  apply (directions n).closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with s he
  rw [zero_add]
  exact (directions n).smul_mem _ ((directions n).sub_mem (e _ he) (e _ hs.self_of_nhds))

def Profile.locus (p : Profile n) : Set (Mat n) := {X | Tangent X ∧ p.Stationary X}

theorem Profile.velocity_null (p : Profile n) (h : Velocity p.locus X Y) : p.Radical X Y := by
  refine ⟨h.tangent (fun _ e => e.1),fun V hv => ?_⟩
  obtain ⟨f,hf,hd,hs⟩ := h
  have he := (p.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hg := (he _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 hg
  have hz : (fun _ => (0:ℝ)) =ᶠ[𝓝 0] fun s => fderiv ℝ p.val (f s) V :=
    hs.mono fun s hs => (hs.2 _ hv).symm
  rw [hf] at hh
  exact (hh.congr_of_eventuallyEq hz).unique (hasDerivAt_const ..)

theorem Profile.orbit_sub (p : Profile n) (h : X ∈ p.locus) : Orbit X ⊆ p.locus := by
  rintro Y ⟨U,rfl⟩
  exact ⟨tangent_conj _ h.1,(p.conjugate U _).mpr h.2⟩

theorem Velocity.adjoint (h : Velocity (Orbit X) X Y) (U : unitary (Mat n)) :
    Velocity (Orbit (ad U X)) (ad U X) (ad U Y) := by
  obtain ⟨f,hf,hd,hs⟩ := h
  have he := (ad U).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨fun s => ad U (f s),congrArg _ hf,he,?_⟩
  rw [orbit_eq (show ad U X ∈ Orbit X from ⟨U,rfl⟩)]
  exact hs.mono fun s hs => (ad_orbit U _ _).mpr hs


theorem bracket_curve (X : Mat n) (h : Tangent Y) :
    Velocity (Orbit X) X (Y*X-X*Y) := by
  let u := fun r : ℝ => NormedSpace.exp (r • Y)
  have h0 : u 0 = 1 := by simp [u]
  have he := (hasDerivAt_id' (0:ℝ)).smul_const Y
  rw [one_smul] at he
  have hd : HasDerivAt u Y 0 :=
    (exp_strict (A := Mat n)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (zero_smul _ _).symm
  have hh := (hd.mul_const X).fun_mul hd.star
  simp only [h0,star_one,mul_one,one_mul,h.1,mul_neg,← sub_eq_add_neg] at hh
  refine ⟨fun s => u s * X * star (u s),by simp [h0],hh,Eventually.of_forall fun s => ?_⟩
  exact ⟨⟨u s,(Matrix.mem_specialUnitaryGroup_iff.mp (h.path s)).1⟩,rfl⟩
end
end HeatKernel.FirstFoot.Branches
