module

public import FourTermBound.DVDDBilinear
public import FourTermBound.DVPartnerResidual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

def lattice (x : Pt m) (p : Pt d) : Twin m d := (asReal x,asReal p)
def vertical (m : ℕ) (y : Vec d) : Twin m d := (0,y)

def graph (A : Line m d) : Pt m →+ Twin m d where
  toFun x := (asReal x,A x)
  map_zero' := by simp [asReal_zero]
  map_add' x y := by
    exact Prod.ext (funext fun _ => Int.cast_add _ _) (map_add A x y)

/-- The coefficient denominator, in the ambient integer coordinates. -/
def Integral (q : ℕ) (F : Bi (Twin m d)) :=
  ∀ x y p r, ∃ k : ℤ, (q:ℝ) * F (lattice x p) (lattice y r) = k

lemma graph_multiple (ha : Fractions q A) (hp : 0 < q) (x : Pt m) :
    ∃ t p, (q:ℝ) • graph A x = lattice t p := by
  obtain ⟨U,hu,_⟩ := ha
  refine ⟨fun i => (q:ℤ)*x i,U x,Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · change (q:ℝ)*(x i:ℝ) = ((q:ℤ)*x i:ℤ)
    push_cast
    rfl
  change (q:ℝ)*A x i = (U x i:ℝ)
  rw [hu,DQ.frac]
  field_simp

lemma Integral.graph (h : Integral q F) (ha : Fractions q' A) (hp : 0 < q')
    (x y : Pt m) :
    ∃ k : ℤ, ((q*(q'*q'):ℕ):ℝ) * F (DD.graph A x) (DD.graph A y) = k := by
  obtain ⟨t,p,hx⟩ := graph_multiple ha hp x
  obtain ⟨s,r,hy⟩ := graph_multiple ha hp y
  obtain ⟨k,hk⟩ := h t s p r
  refine ⟨k,?_⟩
  simp only [← hx,← hy,map_smul,LinearMap.smul_apply,smul_eq_mul] at hk
  push_cast
  rw [← hk]
  ring

lemma Integral.diagonal (h : Integral q F) (hp : 0 < q) (hb : (q:ℝ) ≤ exp L)
    (ha : RationalAt B A) :
    RationalAt (L+(B+B)+1) (Bi.half F (DD.graph A)) := by
  obtain ⟨p,hp',he,ha⟩ := ha
  exact Bi.rational_half _ _ (Nat.mul_pos hp (Nat.mul_pos hp' hp'))
    (denom_prod hb (denom_prod he he)) (h.graph ha hp')

end DD
end FourTerm
