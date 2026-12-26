module

public import FourTermBound.DVCharacterLaw
public import FourTermBound.DVPairedDiagonal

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

namespace ScalarPartner
variable (G : Law d k) (u : Pt k) (g : Orbit n d k)

lemma opposite_iso :
    (character G (-u) g).Isotropic u G (diagonalRows d) := by
  dsimp only [Isotropic,character]
  rintro ⟨x,y⟩ ⟨x',y'⟩ hx hy
  have he := (diagonal_zero x y).mp hx
  have hh := (diagonal_zero x' y').mp hy
  change rowValue u (G.cross x x') + (projectedLaw G (-u)).cross y y' 0 = 0
  rw [projected_cross,neg_row,he,hh,add_neg_cancel]

def opposite (P : DI.Sample.Path n J.n) (hL : 0 ≤ L) :
    (character G (-u) g).Factor u G J L P (pull g P) where
  R := diagonalRows d
  low := diagonal_height hL
  iso := opposite_iso _ _ _
  V := ⟨0,0,0,0,zero_slow,zero_rat hL,zero_slow,zero_rat hL⟩
  fits y := by
    apply (diagonal_zero _ _).mpr
    change direction (pull g P) y - 0 - 0 = direction g (motion P.1 y) - 0 - 0
    rw [sub_zero,sub_zero,sub_zero,sub_zero]
    exact congrArg Prod.fst (principal.pull g P y)
  z := 0
  t := 0
  zs := zero_slow
  tr := zero_rat hL
  zp := pure_zero
  tp := pure_zero
  equation y := by
    change rowValue u (principal (pull g P) y).2 + rowValue (-u) (principal g (motion P.1 y)).2 -
      (rowValue u (correction G 0 _ 0) + correction (projectedLaw G (-u)) 0
        (direction g (motion P.1 y) - 0 - 0) 0 0) = 0+0
    rw [principal.pull,neg_row,no_correction,no_correction]
    simp [rowValue]

end ScalarPartner

end DH
end FourTerm
