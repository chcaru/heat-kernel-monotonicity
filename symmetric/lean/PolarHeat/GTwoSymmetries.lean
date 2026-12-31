/-
Test each of the two G₂ triples independently, hence even if one multiplicity vanishes.
-/
import PolarHeat.LengthStabilizer
import PolarHeat.HexSymmetry

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

variable {D : Subgroup (V ≃ₗᵢ[ℝ] V)} {w : Mirror V} {A B C Z : V}

def triple (A B : V) : Fin 3 → Factor V :=
  ![⟨A,1,one_pos.le⟩,⟨B,1,one_pos.le⟩,⟨A+B,1,one_pos.le⟩]

omit [InnerProductSpace ℝ V] in
lemma triple_mass (A B : V) (g : V → ℝ) :
    mass (triple A B) g = g A + g B + g (A+B) := by
  simp [mass,Fin.sum_univ_three,triple]

lemma hex_preserved (h : HexFrame r u v) (ht : T ∈ reflections ![u,v]) (g : V → ℝ)
    (hg : Function.Even g) :
    let A := rescale r u
    let B := rescale (3*r) v
    shortHex A B (g ∘ T) = shortHex A B g ∧ longHex A B (g ∘ T) = longHex A B g := by
  intro A B
  let f := triple ((2:ℝ) • B) (A-B)
  let k := triple ((2:ℝ) • A) (- (A-(3:ℝ) • B))
  have hf (g : V → ℝ) : mass f g = shortHex A B g := by
    rw [show f = _ from rfl,triple_mass,shortHex,PDE.pair,
      show (2:ℝ) • B + (A-B) = A+B by module,add_assoc]
  have hk (g : V → ℝ) (hg : Function.Even g) : mass k g = longHex A B g := by
    rw [show k = _ from rfl,triple_mass,longHex,PDE.pair,
      show (2:ℝ) • A + -(A-(3:ℝ) • B) = A+(3:ℝ) • B by module,hg,add_assoc]
  have fs : HexList f A B := ⟨1,0,zero_le_one,le_rfl,fun q _ => by simp [hf]⟩
  have kl : HexList k A B := ⟨0,1,le_rfl,zero_le_one,fun q hq => by simp [hk q hq]⟩
  rw [← hf,← hf,← hk _ (even_comp hg T),← hk _ hg]
  exact ⟨preserves (s := mass f) (fun _ => h.invariant fs) ht g hg,
    preserves (s := mass k) (fun _ => h.invariant kl) ht g hg⟩
end
end PolarHeat.Enlarged
