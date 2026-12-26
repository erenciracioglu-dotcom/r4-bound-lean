module

public import FourTermBound.DVDHFreeze
public import FourTermBound.DVDHChoose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

variable {P : DI.Sample.Path n J.n} {g : Orbit n A.d A.k} {Q : Exterior V H A.d A.k}
  {v : Vec A.k}

def raw (A : DI.Item) (g : Orbit n A.d A.k) (P : DI.Sample.Path n J.n)
    (Q : Exterior V H A.d A.k) (y : Pt J.n) :=
  Q.evaluate A.F y (pointAt g (site P y))

def reading (A : DI.Item) (g : Orbit n A.d A.k) (P : DI.Sample.Path n J.n)
    (Q : Exterior V H A.d A.k) (v : Vec A.k) (w : Pt n → ℝ) (y : Pt J.n) :=
  w (site P y) * Q.atPoint A.F v y (pointAt g (site P y))

lemma reading_le (hw : ∀ x, |w x| ≤ 1) (y : Pt J.n) : reading A g P Q v w y ≤ 2 := by
  rw [reading,Exterior.shifted]
  apply le_trans _ (by norm_num : (1:ℝ) ≤ 2)
  exact (mul_le_of_le_one_left (A.F.cap _ _).1 ((le_abs_self _).trans (hw _))).trans (A.F.cap _ _).2

include hh hv
lemma locate (hn : (J.n:ℝ) ≤ b) (hf : Data A.F b)
    (hw : ∀ x, |w x| ≤ 1) (hc : Bounded v 1)
    (ht : 98*exp (-b)/100 < avg V.support (reading A g P Q v w))
    (W : Plan V (Q.q^2) (pieces H)) :
    ∃ j ∈ keys A.d A.k H, ∃ x ∈ W.starts,
      exp (-b)/4 ≤ carried A (placed A.F H j g) (W.piece x) w P := by
  obtain ⟨x,hx,hs⟩ := choose_piece hh W hn (reading A g P Q v w)
    (fun i y => w (site P y) * (placed A.F H (Q.code W v i) g).test A.F (site P y))
    (fun y _ => reading_le hw y)
    (fun i hi y hy => Q.weighted hh hv hc W hf hi hy g _ (hw _)) ht
  exact ⟨_,Q.code_mem hh hc W hx,_,hx,hs⟩

omit hh hv in
def realizable (A : DI.Item) (V : Progressions J.n) (H : ℝ)
    (g : Orbit n A.d A.k) (P : DI.Sample.Path n J.n) (u : Pt J.n → Signal.Pair A.d A.k) :=
  ∃ Q : Exterior V H A.d A.k, ∀ y ∈ V.support, u y = raw A g P Q y

omit hh hv in
def related (A : DI.Item) (V : Progressions J.n) (b H : ℝ)
    (w : Pt n → ℝ) (g : Orbit n A.d A.k) (P : DI.Sample.Path n J.n) :=
  ∃ g₀ : Orbit J.n A.d A.k, exp (-b) ≤ A.score V (w ∘ site P) g₀ ∧
    Signal.Contact b (exp (-b)) A.F V.support (w ∘ site P) g₀.X g₀.Z
      (realizable A V H g P)

omit hv in
lemma related.score (hw : ∀ x, |w x| ≤ 1) (h : related A V b H w g P) :
    ∃ (Q : Exterior V H A.d A.k) (v : Vec A.k), Bounded v 1 ∧
      98*exp (-b)/100 < avg V.support (reading A g P Q v w) := by
  obtain ⟨g₀,hg,ht⟩ := h
  obtain ⟨u,⟨Q,hQ⟩,v,hv,hs⟩ := ht.transfer hh.big V.present (fun _ _ => hw _)
    (reduced hh.big) hg
  refine ⟨Q,v,hv,hs.trans_eq (avg.congr ?_)⟩
  intro i hi
  rw [hQ i hi,reading,Exterior.shifted]
  rfl

end DH
end FourTerm
