module

public import FourTermBound.DVRowChange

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

namespace DivisionPair
variable (V : DivisionPair J d f L) (Z : DivisionPair J d f B)
  {X : Line J.n d} {Y : Line J.n f}


variable {Z₀ Z₁ z t : Pt J.n → Vec k} {i : Fin k}

def Equation (S₀ : Frame k) (G : Law d k) (W : Law f k) (i : Fin k)
    (X : Line J.n d) (Y : Line J.n f) (Z₀ Z₁ : Pt J.n → Vec k) (C : ℝ) :=
  ∃ z t : Pt J.n → Vec k, Slow J C z ∧ RationalAt C t ∧ Pure z ∧ Pure t ∧
    V.Residual S₀ G W i X Y Z₀ Z₁ z t

theorem transfer (H : Geometry B G W S₀ M₀ T K₀) (hs : L ≤ B)
    (hd : ((d+f:ℕ):ℝ) ≤ B) (hb : lowRows R L)
    (hn : ∀ i, exp (8*B) < edge J i)
    (hi : ∀ x y, vanishes R x → vanishes R y → joint S₀ G W x y i = 0)
    (h : V.Fits R X Y) (h' : Z.Fits R X Y)
    (he : V.Equation S₀ G W i X Y Z₀ Z₁ L) :
    Z.Equation S₀ G W i X Y Z₀ Z₁ (9*B) := by
  obtain ⟨z,t,hz,ht,hz',ht',he⟩ := he
  obtain ⟨ha,hc⟩ := V.differences Z H.level hs hd hb h h' hn
  exact ⟨_,_,V.shifted_slow Z H hs hz,V.shifted_rat Z hs ht,hz'.sub both_pure,ht'.sub both_pure,
    V.shift Z h ha hc hi he⟩

variable {C A₀ : ℝ}

theorem collect (hc : 0 ≤ C) (he : C ≤ A₀) (hd : (k:ℝ)*C ≤ A₀)
    (h : ∀ i, i ∉ S₀.free → V.Equation S₀ G W i X Y Z₀ Z₁ C) :
    ∃ z t : Pt J.n → Vec k, Slow J A₀ z ∧ RationalAt A₀ t ∧ Pure z ∧ Pure t ∧
      ∀ i, i ∉ S₀.free → V.Residual S₀ G W i X Y Z₀ Z₁ z t := by
  have ha (i : Fin k) : ∃ z t : Pt J.n → Vec k,
      Slow J C z ∧ RationalAt C t ∧ Pure z ∧ Pure t ∧
      (i ∉ S₀.free → V.Residual S₀ G W i X Y Z₀ Z₁ z t) := by
    by_cases hi : i ∈ S₀.free
    · exact ⟨0,0,zero_slow,zero_rat hc,pure_zero,pure_zero,fun hh => (hh hi).elim⟩
    obtain ⟨z,t,hz,ht,hz',ht',hm⟩ := h i hi
    exact ⟨z,t,hz,ht,hz',ht',fun _ => hm⟩
  choose z t hz ht hz' ht' hm using ha
  exact ⟨combineRows z,combineRows t,(Collected.slow hz).raise he,
    (Collected.rational ht).raise hd,Collected.pure hz',Collected.pure ht',
    fun i hi y => hm i hi y⟩

end DivisionPair

end DH
end FourTerm
