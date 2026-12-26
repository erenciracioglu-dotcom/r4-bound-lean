module

public import FourTermBound.DVTwinSeparate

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

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

/-- The two slow and two rational terms in the horizontal blocks. -/
structure DivisionPair (J : Box) (d f : ℕ) (L : ℝ) where
  e : Line J.n d
  r : Line J.n d
  E : Line J.n f
  D : Line J.n f
  es : Slow J L e
  rr : RationalAt L r
  Es : Slow J L E
  Dr : RationalAt L D

namespace DivisionPair
variable (V : DivisionPair J d f L) (Z : DivisionPair J d f B)
  {X : Line J.n d} {Y : Line J.n f}

def left (y : Pt J.n) : Twin d f := (V.e y,V.E y)
def right (y : Pt J.n) : Twin d f := (V.r y,V.D y)
def fast (X : Line J.n d) (Y : Line J.n f) (y : Pt J.n) : Twin d f :=
  (X y-V.e y-V.r y,Y y-V.E y-V.D y)

def Fits (R : System d f) (X : Line J.n d) (Y : Line J.n f) :=
  ∀ y, vanishes R (V.fast X Y y)

lemma change (X : Line J.n d) (Y : Line J.n f) (y) :
    V.fast X Y y - (Z.left y-V.left y) - (Z.right y-V.right y) = Z.fast X Y y := by
  ext <;> simp only [fast,left,right,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply] <;> abel

lemma difference (h : V.Fits R X Y) (h' : Z.Fits R X Y) (y) :
    vanishes R ((Z.left y-V.left y)+(Z.right y-V.right y)) := by
  have he : (Z.left y-V.left y)+(Z.right y-V.right y) = V.fast X Y y-Z.fast X Y y := by
    rw [← V.change Z X Y y]
    abel
  rw [he]
  intro r hr
  have eq {d : ℕ} (p : Pt d) (a b : Vec d) :
      rowValue p (a-b) = rowValue p a - rowValue p b := by
    simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [Prod.fst_sub,Prod.snd_sub,eq,eq]
  linarith only [h y r hr,h' y r hr]

lemma differences (hl : 1 ≤ B) (hs : L ≤ B) (hd : ((d+f:ℕ):ℝ) ≤ B)
    (hb : lowRows R L) (h : V.Fits R X Y) (h' : Z.Fits R X Y)
    (hn : ∀ i, exp (8*B) < edge J i) :
    (∀ y, vanishes R (Z.left y-V.left y)) ∧ (∀ y, vanishes R (Z.right y-V.right y)) := by
  have ha : lowRows R B := fun r hr =>
    ⟨fun i => ((hb r hr).1 i).trans (exp_monotone hs),
      fun i => ((hb r hr).2 i).trans (exp_monotone hs)⟩
  exact Stacked.separate_pair (E:=Z.e-V.e) (F₁:=Z.E-V.E) (u:=Z.r-V.r) (v:=Z.D-V.D)
    hl hd ha (Z.es.sub V.es le_rfl hs) (Z.Es.sub V.Es le_rfl hs)
    (Z.rr.sub (V.rr.raise hs)) (Z.Dr.sub (V.Dr.raise hs)) (V.difference Z h h') hn

end DivisionPair

end DH
end FourTerm
