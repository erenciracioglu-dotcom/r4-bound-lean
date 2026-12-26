module

public import FourTermBound.DVPartnerForm
public import FourTermBound.DVExtendPartner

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
    {G : Law d k} 



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

/-- The homogeneous data of one fixed partner, with its chosen integer
central multiplier already included in W and Z. -/
structure ScalarPartner (n : ℕ) where
  d : ℕ
  W : Law d 1
  X : Line n d
  Z : Pt n → Vec 1
  pure : Pure Z

namespace Bundle
open Block
variable (a : Fin k → ScalarPartner n)

abbrev Index := Σ i, Fin (a i).d
def total := Fintype.card (Index a)
def number : Index a ≃ Fin (total a) := Fintype.equivFin _

def position (i : Fin k) : Fin (a i).d ↪ Fin (total a) where
  toFun j := number a ⟨i,j⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj ((number a).injective h)).2

lemma dimension (hd : ∀ i, ((a i).d:ℝ) ≤ L) : (total a:ℝ) ≤ k*L := by
  simp only [total,Index,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => hd i)

def X : Line n (total a) where
  toFun y j := let p := (number a).symm j
               (a p.1).X y p.2
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

def Z (y : Pt n) : Vec k := fun i => (a i).Z y 0

def W := stackedLaw fun i => liftLaw (position a i) (a i).W

lemma X_at (i : Fin k) (y : Pt n) : Block.read (position a i) (X a y) = (a i).X y := by
  ext j
  exact congrArg (fun p : Index a => (a p.1).X y p.2)
    ((number a).symm_apply_apply ⟨i,j⟩)

lemma Z_pure : Pure (Z a) :=
  ⟨fun i => (a i).pure.quad 0,funext fun i => congrFun (a i).pure.zero 0,
   fun y => funext fun i => congrFun ((a i).pure.even y) 0⟩

lemma W_at (x y : Vec (total a)) (i : Fin k) :
    (W a).cross x y i =
      (a i).W.cross (Block.read (position a i) x) (Block.read (position a i) y) 0 := by
  rw [W,stacked_cross,lift_cross]

lemma W_low (h : ∀ i, LowLaw (a i).W L) : LowLaw (W a) L :=
  stacked_low _ fun i => lift_low _ (h i)

def group (S : Frame k) : Pairs n d k (total a) :=
  ⟨S,W a,X a,Z a,Z_pure a,fun _ => ∅⟩

end Bundle

end DH
end FourTerm
