module

public import FourTermBound.DVFreezeDenom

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

variable {L B : ℝ} {g : Orbit n A.d A.k} {K₀ : Vec A.d →ₗ[ℝ] Vec A.d}
  {P : DI.Sample.Path n J.n} {R : Rule (DI.Sample.Path n J.n)}


lemma Param.zero : Param (d:=d) 0 L := by
  constructor
  · exact fun _ => ⟨0,by ext; simp [asReal]⟩
  intro u t ht _ i
  simp only [LinearMap.zero_apply,Pi.zero_apply,abs_zero]
  positivity

def trivialTop (g : Orbit n d k) (P : DI.Sample.Path n J.n) (H₀ : AddSubgroup (Vec k))
    (hL : 0 ≤ L) : Top F H₀ J L g 0 1 P (pull g P) where
  e := still _ (0,0)
  r₀ := still _ (0,0)
  θ := 0
  affine := Phase.Coordinates.const 0
  small _ _ := by
    constructor <;> intro _ <;> simp [pointAt,still] <;> positivity
  positive := Nat.zero_lt_one
  denom := by rw [Nat.cast_one]; exact one_le_exp hL
  rat := ⟨0,0,fun _ => by ext <;> simp [pointAt,still,DQ.pair,DQ.frac],
    by simp [Smoothing.Matches]⟩
  iso := by simp [Law.cross_zero]
  commute := by
    intro u x
    rw [LinearMap.zero_apply,Signal.cross_reverse,Law.cross_zero,neg_zero]
    exact H₀.zero_mem
  relation y := by
    simp only [principal.still,principal.pull,fast,LinearMap.zero_apply,
      add_zero,Prod.mk.eta,Signal.start_zero,Law.prod_zero]
    exact Signal.ModCenter.refl _

lemma hasTop.direct (hb : 100 ≤ b) (hf : Data A.F b) (hL : 0 ≤ L)
    (hs : exp (-b) ≤ carried A g (whole J) w P) : hasTop J b L A w g 0 P :=
  ⟨pull g P,Signal.decomposition hb hf,1,hs,⟨trivialTop g P _ hL⟩⟩

end DH
end FourTerm
