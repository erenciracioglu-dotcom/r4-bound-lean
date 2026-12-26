module

public import FourTermBound.DVDHPrincipal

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

open Smoothing Signal.Selection
variable {p l : ℕ} {f f' : Pt n → Vec d} {L B : ℝ}

def Fractions (q : ℕ) (f : Pt n → Vec d) :=
  ∃ U : Pt n → Pt d, (∀ y, f y = DQ.frac q (U y)) ∧
    ∀ l x y, Matches l x y → Matches l (U x) (U y)

lemma Fractions.zero (q : ℕ) : Fractions q (n:=n) (d:=d) 0 := by
  refine ⟨0,fun _ => ?_,?_⟩
  · ext
    simp [DQ.frac]
  simp [Matches]

lemma Fractions.plus (h : Fractions p f) (h' : Fractions q f') (hp : 0 < p) (hq : 0 < q) :
    Fractions (p*q) (fun y => f y + f' y) := by
  obtain ⟨X,hX,hx⟩ := h
  obtain ⟨Y,hY,hy⟩ := h'
  exact ⟨fun y => Phase.merge p q (X y) (Y y),
    fun y => by simp only [Phase.merge_at hp hq,hX,hY],
    fun _ x y e => Phase.merge_mod _ _ (hx _ _ _ e) (hy _ _ _ e)⟩

lemma Fractions.extend (h : Fractions q f) (hp : 0 < p) (hq : 0 < q) :
    Fractions (p*q) f := by
  simpa only [Pi.zero_apply,zero_add] using
    (Fractions.zero p).plus h hp hq

lemma Fractions.neg (h : Fractions q f) : Fractions q (fun y => -f y) := by
  obtain ⟨X,hX,hx⟩ := h
  refine ⟨fun y => -X y,fun y => ?_,fun l x y e i => ?_⟩
  · simp only [hX]
    ext
    simp [DQ.frac,neg_div]
  simp only [Pi.neg_apply,neg_sub_neg]
  exact dvd_neg.mp (by rw [neg_sub]; exact hx l _ _ e i)

lemma Fractions.lift (h : Fractions q f) (hq : 0 < q) (S : DK.Frame d) :
    Fractions (denominator S*q) (fun y => inverse S (f y)) := by
  obtain ⟨X,hX,hx⟩ := h
  exact ⟨fun y => numerator S (X y),fun y => by simp only [hX,fraction S _ q hq],
    fun _ x y e => numerator_mod _ (hx _ x y e)⟩

lemma Fractions.cross {g : Law d k} (h : Fractions p f) (h' : Fractions q f') :
    Fractions (p*q) (fun y => g.cross (f y) (f' y)) := by
  obtain ⟨X,hX,hx⟩ := h
  obtain ⟨Y,hY,hy⟩ := h'
  exact ⟨fun y => intCross g (X y) (Y y),
    fun y => by simp only [Phase.cross_at,hX,hY],
    fun _ x y e => Phase.cross_mod _ (hx _ _ _ e) (hy _ _ _ e)⟩

end DH
end FourTerm
