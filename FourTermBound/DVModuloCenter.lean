module

public import FourTermBound.DVTwoProjections
public import FourTermBound.DVLeftBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

def ModCenter (H : AddSubgroup (Vec k)) (x y : Pair d k) :=
  x.1 = y.1 ∧ y.2-x.2 ∈ H

namespace ModCenter
lemma refl (x : Pair d k) : ModCenter H x x :=
  ⟨rfl,by rw [sub_self]; exact H.zero_mem⟩

lemma symm (h : ModCenter H x y) : ModCenter H y x :=
  ⟨h.1.symm,by rw [← neg_sub]; exact H.neg_mem h.2⟩

lemma trans (h : ModCenter H x y) (h' : ModCenter H y w) : ModCenter H x w :=
  ⟨h.1.trans h'.1,by rw [← sub_add_sub_cancel w.2 y.2 x.2]; exact H.add_mem h'.2 h.2⟩

lemma congr (G : Law d k) {u v : Pair d k}
    (h : ModCenter H x y) (h' : ModCenter H u v) :
    ModCenter H (G.prod x u) (G.prod y v) := by
  simp only [ModCenter,Law.prod,h.1,h'.1,add_sub_add_right_eq_sub,add_sub_add_comm,true_and]
  exact H.add_mem h.2 h'.2

lemma left (G : Law d k) (w : Pair d k) (h : ModCenter H x y) :
    ModCenter H (G.prod w x) (G.prod w y) := congr G (refl w) h

lemma right (G : Law d k) (w : Pair d k) (h : ModCenter H x y) :
    ModCenter H (G.prod x w) (G.prod y w) := congr G h (refl w)

lemma agrees (h : ModCenter H x y) (F : Test d k) : equivalent F H x y := by
  refine ⟨_,h.2,fun t => ?_⟩
  rw [h.1,show x.2+(t+(y.2-x.2)) = y.2+t by abel]

lemma read (h : ModCenter H x y) (F : Test d k) :
    (projected F H).read x = (projected F H).read y :=
  projected_same F H (h.agrees F)
end ModCenter

lemma equivalent.symm (h : equivalent F H x y) : equivalent F H y x := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨-u,H.neg_mem hu,fun r => ?_⟩
  simpa only [neg_add_cancel_right] using (he (r + -u)).symm

lemma equivalent.trans (h : equivalent F H x y) (h' : equivalent F H y w) :
    equivalent F H x w := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := h'
  exact ⟨v+u,H.add_mem hv hu,fun r => by rw [← add_assoc r,he,hf]⟩

lemma equivalent.right_lattice (F : Test d k) (x : Pair d k) (p : Pt d) (q : Pt k) :
    equivalent F H x (F.G.prod x (asReal p,asReal q)) := by
  simpa only [add_zero,Law.prod] using lattice p q H.zero_mem F x.1 x.2

end Signal
end FourTerm
