/-
The two unit arms of type D select the origin of the orthogonal coordinate system.
-/
import PolarHeat.OrthogonalShift
import PolarHeat.ForkGram

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Prong
open Signed
variable {l : ℕ} (h : Prong R q 1 l v b) (f : Frame R q)
include h f

theorem origin (he : ‖v 0‖^2 = 2*ρ) :
    ∃ x, ‖x‖^2 = ρ ∧ b = x+(x+v 0) ∧ ∀ i ≤ 1+l, ⟪x,v i⟫ = -ρ * delta i 0 := by
  refine ⟨(1/2:ℝ) • (b-v 0),?_,by module,?_⟩
  · rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),norm_sub_sq_real,
      (h.extra_data f).1,he,h.away 0 (by omega) (by decide)]
    ring
  intro i hi
  rw [real_inner_smul_left,inner_sub_left,h.side f he hi,h.gram f he (by omega) hi,delta]
  simp only [Nat.succ_ne_zero,or_false]
  split_ifs <;> first | omega | ring

theorem data (he : ‖v 0‖^2 = 2*ρ) (hx : ‖x‖^2 = ρ) (hb : b = x+(x+v 0))
    (ha : ∀ i ≤ 1+l, ⟪x,v i⟫ = -ρ * delta i 0) :
    ∃ s u, Data R ρ s u (mult R (v 0)) (Shifted (n := 1+l) v x) := by
  let p := Shifted (n := 1+l) v x
  let i : Fin (1+l+2) := ⟨0,by omega⟩
  let j : Fin (1+l+2) := ⟨1,by omega⟩
  have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hv : b = p i+p j := by
    change b = (x+partials v 0)+(x+partials v 1)
    rw [partials_succ,partials_zero,add_zero,zero_add,hb]
  have hs : space p = ⊤ := by
    apply top_unique
    rw [← f.span,Submodule.span_le]
    intro y hy
    rcases h.full _ hy with rfl|⟨k,hk,rfl⟩
    · rw [hv]
      exact (space _).add_mem (space_mem _ i) (space_mem _ j)
    exact Plain.in_space _ hk
  have hp := h.shifted_axes f he hx ha
  have hm := f.active.mpr (h.vertex 0 (by omega)).1.1
  have hd := h.steps f hp
  refine ⟨_,_,hd.data f.toSystem hm hs ?_ hij ?_⟩
  · have hs' (y) (hy : y ∈ base R q) : Form p y := by
      rcases h.full _ hy with rfl|⟨k,hk,rfl⟩
      · exact Or.inr (Or.inr ⟨_,_,hij,Or.inr (Or.inl hv)⟩)
      exact Plain.edge_form _ hk
    exact fun _ hz => hp.contains f hs' (fun _ hy ht => (h.reduced_at f (by omega) hy ht).elim) hz
  rw [← hv]
  exact (h.extra_data f).2.1

theorem d_series (hl : 0 < l) (t : Tie R) : Nonempty (Cartan R) := by
  let ρ := ‖v 0‖^2 / 2
  have he : ‖v 0‖^2 = 2*ρ := by unfold ρ;ring
  obtain ⟨x,hx,hb,ha⟩ := h.origin f he
  obtain ⟨s,u,hd⟩ := h.data f he hx hb ha
  exact hd.family f.toSystem t (f.active.mpr (h.vertex _ (by omega)).1.1) (by omega) (by intros;omega)

end Prong

end
end PolarHeat.Dynkin
