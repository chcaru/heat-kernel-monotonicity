/-
The normalized first elementary term, including the conjugate and middle cases.
-/
import PolarHeat.FundamentalShell
import PolarHeat.SignedOrbitSum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

variable {A : Packet V} (h : Frame r e)
    (p : ∀ i j, A.Symmetry (Harmonic.reflect (root r e i j)))
include h p

lemma Frame.single_packet (hd : 0 < d) (hw : 2*d ≤ n)
    (ha : ∃ v ∈ A.S, v ≠ 0) (hs : ∀ v ∈ A.S, v ≠ 0 → Singles r e d v) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, A.poly x = A.c 0 + a * (elementary r e d x).re := by
  have hh (v) (hv : v ∈ A.S) (hn : v ≠ 0) : v ∈ shell r e d ∨ -v ∈ shell r e d := by
    obtain ⟨s,hc,hv|hv⟩ := hs _ hv hn
    · exact Or.inl (mem_shell.mpr ⟨s,hc,hv.symm⟩)
    exact Or.inr (mem_shell.mpr ⟨s,hc,by rw [hv,neg_neg]⟩)
  have ht : 0 ∉ shell r e d := by
    intro he
    obtain ⟨s,hc,hv⟩ := mem_shell.mp he
    exact h.omega_ne (by omega) (by omega) hv
  have he (u) (hu : u ∈ shell r e d) (v) (hv : v ∈ shell r e d) : A.c u = A.c v := by
    obtain ⟨s,hc,rfl⟩ := mem_shell.mp hu
    obtain ⟨t,ht,rfl⟩ := mem_shell.mp hv
    exact h.same_size p (hc.trans ht.symm)
  have hn : (∀ v ∈ shell r e d, -v ∈ shell r e d) ∨
      (∀ v ∈ shell r e d, -v ∉ shell r e d) := by
    by_cases hx : 2*d = n
    · exact Or.inl fun _ hv => (h.middle_iff hd hw hv).mpr hx
    exact Or.inr fun _ hv => mt (h.middle_iff hd hw hv).mp hx
  obtain ⟨a,hp,hf⟩ := A.signed_sum ha hh ht he hn
  exact ⟨a,hp,fun x => by rw [hf,h.shell_sum]⟩

end
end PolarHeat.TypeA
