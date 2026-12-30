/-
The complete list of numbered connected diagrams for a crystallographic root system.
-/
import PolarHeat.DiagramFork

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

inductive Layout : Prop
  | point (a : A) (all : ∀ x, x = a)
  | simple {n p} (h : G.Spine n p) (pos : 0 < n) (full : Entire n p)
      (unit : ∀ i < n, G.w (p i) (p (i+1)) = 1)
  | double {n p} (h : G.Spine n p) (pos : 0 < n) (full : Entire n p)
      (edge : G.w (p 0) (p 1) ^ 2 = 2) (unit : ∀ i, 0 < i → i < n → G.w (p i) (p (i+1)) = 1)
  | triple {p} (h : G.Spine 1 p) (full : Entire 1 p) (edge : G.w (p 0) (p 1) ^ 2 = 3)
  | middle {p} (h : G.Spine 3 p) (full : Entire 3 p)
      (left : G.w (p 0) (p 1) = 1) (edge : G.w (p 1) (p 2) ^ 2 = 2)
      (right : G.w (p 2) (p 3) = 1)
  | classical {l p b} (h : G.Fork 1 l p b) (pos : 0 < l)
  | exceptional {l p b} (h : G.Fork 2 l p b) (lo : 2 ≤ l) (hi : l ≤ 4)

theorem layout [Nonempty A] : G.Layout := by
  cases G.shape with
  | point a ha => exact .point a ha
  | @ray a b n p h endpt kind =>
    rcases kind with u|⟨d,_⟩|⟨t,rfl⟩
    · exact .simple h.spine h.length (h.lone endpt) (by intro i hi;rw [h.initial hi,u,ite_self])
    · exact .double h.spine h.length (h.lone endpt) (by rwa [h.start,h.first]) h.unit
    exact .triple h.spine (h.lone endpt) (by rwa [h.start,h.first])
  | @chain a b c n m p r h k hne he u kind =>
    have H := h.join k hne
    have hs : Entire (n+m) (paste n p r) := h.path k he
    have hw := fun i hi => h.weight (i := i) k u hi
    rcases kind with w|⟨d,rfl|⟨rfl,rfl⟩⟩
    · exact .simple H (Nat.add_pos_left h.length _) hs (by intro i hi;rw [hw i hi,w,ite_self])
    · refine .double H (by omega) hs ?_ ?_
      · simpa using (congrArg (fun x : ℝ => x ^ 2) (hw 0 (by omega))).trans
          (show (if 0+1 = 1 then G.w a b else (1:ℝ)) ^ 2 = 2 by simpa)
      intro i hi hi'
      rw [hw i hi',if_neg (by omega)]
    exact .middle H hs (by simpa using hw 0 (by omega))
      (by rw [← d];simpa using congrArg (fun x : ℝ => x ^ 2) (hw 1 (by omega)))
      (by simpa using hw 2 (by omega))
  | @fork a b c d n m l p r t h k u h1 h2 h3 endpt eb ec ed short kind =>
    subst n
    have hf := h.fork k u h1 h2 h3 endpt eb ec ed
    rcases kind with rfl|⟨rfl,hl,hu⟩
    · exact .classical hf u.length
    exact .exceptional hf hl hu

end Graph

end
end PolarHeat.Dynkin
