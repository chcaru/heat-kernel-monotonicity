/-
Finite positive even frequency measures and their cosine transforms.
-/
import PolarHeat.WaveProbe

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


structure Packet (V : Type) [NormedAddCommGroup V] where
  S : Finset V
  c : V → ℝ
  even : Function.Even c
  pos : ∀ v ∈ S, 0 < c v
  outside : ∀ v ∉ S, c v = 0

namespace Packet
variable (A : Packet V)

def weight (A : Packet V) (g : V → ℝ) := ∑ v ∈ A.S, A.c v * g v

def poly (A : Packet V) (x : V) := A.weight fun v => wave v x

section
omit [InnerProductSpace ℝ V]

lemma nonneg (v : V) : 0 ≤ A.c v := by
  by_cases hv : v ∈ A.S
  · exact (A.pos v hv).le
  exact (A.outside v hv).ge

lemma mem : v ∈ A.S ↔ A.c v ≠ 0 :=
  ⟨fun h => (A.pos _ h).ne',fun h => by_contra (fun e => h (A.outside _ e))⟩

lemma weight_nonneg {g : V → ℝ} (h : ∀ v ∈ A.S, 0 ≤ g v) : 0 ≤ A.weight g :=
  sum_nonneg fun v hv => mul_nonneg (A.nonneg v) (h v hv)

lemma weight_congr {g f : V → ℝ} (h : ∀ v ∈ A.S, g v = f v) : A.weight g = A.weight f :=
  sum_congr rfl fun v hv => congrArg _ (h v hv)

lemma interchange {α : Type} (T : (α → ℝ) →ₗ[ℝ] ℝ) (g : V → α → ℝ) :
    T (fun x => A.weight (fun v => g v x)) = A.weight (fun v => T (g v)) := by
  have e : (fun x => A.weight (fun v => g v x)) = ∑ v ∈ A.S, A.c v • g v := by
    ext x
    simp [weight,Finset.sum_apply]
  rw [e,map_sum]
  simp [weight]

end

omit [InnerProductSpace ℝ V] in
lemma mem_neg : -v ∈ A.S ↔ v ∈ A.S := by rw [mem,mem,A.even v]

lemma read {g : V → ℝ} {T : (V → ℝ) →ₗ[ℝ] ℝ} (he : ∀ u, T (wave u) = g u) :
    T A.poly = A.weight g := by
  unfold poly
  rw [A.interchange]
  exact A.weight_congr fun v _ => he v

end Packet
end
end PolarHeat.Harmonic
