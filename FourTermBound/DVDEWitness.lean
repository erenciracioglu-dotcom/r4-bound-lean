module

public import FourTermBound.DVDEDetect
public import FourTermBound.DVDETabulate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Torus
variable {α : Type} {s : Finset α} {X : α → Vec m} {f : α → ℝ} {z w : Vec m}

variable {P P' : Progressions n} {w₀ : ℂ} {g : Pt n → ℂ}

variable {T : Forms n}

theorem witness {s : Set (Pt n)} (h₁ : ∀ z ∈ P.support, z ∈ s)
    (h₂ : ∀ z ∈ P'.support, z ∈ s) (ht : LinearForms T)
    (hs : Stable s T L g) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : 2*exp (-L) ≤ gap P P' g)
    (hl : 100 ≤ L) (hm : (T.card:ℝ) ≤ 100*L) (hR : 10000*L*(1+T.card) ≤ R) :
    ∃ p : Pt T.card, smallRow p (exp R) ∧ ∃ c : ℝ, 2*exp (-R) ≤
      ‖phase P c (slopes T p)-phase P' c (slopes T p)‖ := by
  obtain ⟨w,hw,he⟩ := component_pick g P P'
  let S := P.support ∪ P'.support
  have hin (z : Pt n) (hz : z ∈ S) : z ∈ s := (mem_union.mp hz).elim (h₁ z) (h₂ z)
  have hr : Regular S (read T) (component w g) (100*L) (exp (-(60*L))) := by
    intro z hz v hv h
    exact (component_near hw g z v).trans (hs z (hin z hz) v (hin v hv) (read_close h))
  obtain ⟨p,hp,hd⟩ := detect (s:=S) (P:=P) (P':=P') rfl
    (fun x _ => component_range hw hg x) hr (by linarith only [hh,he]) hl hm hR
  refine ⟨p,hp,rowValue p (read T 0),?_⟩
  have he' (x : Pt n) : rowValue p (read T x) = form (rowValue p (read T 0)) (slopes T p) x :=
    congrFun (read_row ht p) x
  have hf : (fun x => wave (rowValue p (read T x))) =
      (fun x => wave (form (rowValue p (read T 0)) (slopes T p) x)) :=
    funext fun x => congrArg wave (he' x)
  rw [hf] at hd
  exact hd

end Torus

end DE
end FourTerm
