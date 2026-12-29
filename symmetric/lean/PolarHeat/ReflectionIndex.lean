/-
Verify simple reflections by indexed lookups. Each target is checked coordinate by coordinate in Lean. An incorrect target pointer cannot certify a transition.
-/
import PolarHeat.CartanWalk

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section


variable {n : ℕ} {l m t : Row n} {i j : Fin n} {B : List (Row n)} {T : Table n}


abbrev Blocks (n : ℕ) := List (List (Row n))
abbrev Targets (n : ℕ) := List (Fin n → ℕ)

def lookup (B : Blocks n) (k : ℕ) : Option (Row n) :=
  B[k/24]?.bind (fun l => l[k%24]?)

def links (B : Blocks n) : List (Row n) → Targets n → Bool
  | [],[] => true
  | a::as,b::bs =>
    decide (∀ i : Fin n, dynkin a i = 0 ∨ lookup B (b i) = some (move a i)) && links B as bs
  | _,_ => false

lemma lookup_mem {X : Blocks n} {k : ℕ} (h : lookup X k = some l) : l ∈ X.flatten := by
  unfold lookup at h
  obtain ⟨b,hb,hl⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_flatten.mpr ⟨b,List.mem_of_getElem? hb,List.mem_of_getElem? hl⟩

def Into (X : Blocks n) (B : List (Row n)) :=
  ∀ l ∈ B, ∀ i, move l i = l ∨ move l i ∈ X.flatten

lemma links_into {X : Blocks n} {C : Targets n} (h : links X B C = true)
    : Into X B := by
  induction B generalizing C with
  | nil => simp [Into]
  | cons a B ih =>
    cases C with
    | nil => simp [links] at h
    | cons b C =>
      simp only [links,Bool.and_eq_true,decide_eq_true_eq] at h
      intro l hl i
      rcases List.mem_cons.mp hl with rfl|he
      · rcases h.1 i with hz|ht
        · have he : move l i = l := by ext j;simp [move,hz]
          exact Or.inl he
        exact Or.inr (lookup_mem ht)
      exact ih h.2 l he i

lemma into_append {X : Blocks n} {A : List (Row n)} :
    Into X (A++B) ↔ Into X A ∧ Into X B := by
  simp only [Into,List.mem_append,or_imp,forall_and]

def encode (e : Position n) (l : Row n) : ℤ :=
  (List.ofFn l).foldl (fun b a => 32*b+a) (e.height l)

def ordered (e : Position n) (B : List (Row n)) := (B.map (encode e)).IsChain (· < ·)

instance (e : Position n) (B : List (Row n)) : Decidable (ordered e B) := by
  unfold ordered;infer_instance

lemma ordered.nodup {e : Position n} (h : ordered e B) : B.Nodup :=
  List.Nodup.of_map (encode e) (h.pairwise.imp fun he => ne_of_lt he)


lemma into_stable {X : Blocks n} (he : X.flatten = B) (h : Into X B) : Stable B := by
  intro l hl i
  rcases h _ hl i with hv|hv
  · rwa [hv]
  rwa [he] at hv
end
end PolarHeat.Exceptional
