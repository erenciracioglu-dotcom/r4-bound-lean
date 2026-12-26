module

public import FourTermBound.DVPairSplitting
public import FourTermBound.DVBothCross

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

def Residual (S₀ : Frame k) (G : Law d k) (W : Law f k) (i : Fin k)
    (X : Line J.n d) (Y : Line J.n f) (Z₀ Z₁ z t : Pt J.n → Vec k) :=
  ∀ y, (rowsMap S₀ (Z₀ y) + Z₁ y -
    pairCorrection S₀ G W (V.left y) (V.fast X Y y) (V.right y)) i = z y i + t y i

def plusSlow (S₀ : Frame k) (G : Law d k) (W : Law f k) (z : Pt J.n → Vec k) :=
  fun y => z y - bothCross S₀ G W (Z.e-V.e) (Z.E-V.E) V.e V.E y

def plusRat (S₀ : Frame k) (G : Law d k) (W : Law f k) (t : Pt J.n → Vec k) :=
  fun y => t y - bothCross S₀ G W V.r V.D (Z.r-V.r) (Z.D-V.D) y

lemma shift (h : V.Fits R X Y)
    (ha : ∀ y, vanishes R (Z.left y-V.left y))
    (hc : ∀ y, vanishes R (Z.right y-V.right y))
    (hi : ∀ x y, vanishes R x → vanishes R y → joint S₀ G W x y i = 0)
    (he : V.Residual S₀ G W i X Y Z₀ Z₁ z t) :
    Z.Residual S₀ G W i X Y Z₀ Z₁ (V.plusSlow Z S₀ G W z) (V.plusRat Z S₀ G W t) := by
  intro y
  have hx := shifted_residual (e:=V.left y) (r:=V.right y) (u:=V.fast X Y y)
    (a:=Z.left y-V.left y) (c:=Z.right y-V.right y) (x:=Z₀ y) (z:=Z₁ y)
    (E:=z y) (D:=t y) (hi _ _ (ha y) (h y)) (hi _ _ (h y) (hc y))
    (hi _ _ (ha y) (hc y)) (he y)
  rw [V.change Z X Y y,add_sub_cancel,add_sub_cancel] at hx
  exact hx

lemma shifted_slow (H : Geometry B G W S₀ M₀ T K₀) (h : L ≤ B)
    (he : Slow J L z) : Slow J (9*B) (V.plusSlow Z S₀ G W z) := by
  have ha : Slow J (B+1) (Z.e-V.e) := Z.es.sub V.es le_rfl h
  have hc : Slow J (B+1) (Z.E-V.E) := Z.Es.sub V.Es le_rfl h
  have hx := H.slow ha hc (V.es.raise h) (V.Es.raise h)
  exact (he.sub hx (by linarith only [h,H.level]) le_rfl).raise
    (by linarith only [H.level])

lemma shifted_rat (h : L ≤ B) (he : RationalAt L t) :
    RationalAt (9*B) (V.plusRat Z S₀ G W t) := by
  have ha : RationalAt (B+B) (Z.r-V.r) := Z.rr.sub (V.rr.raise h)
  have hc : RationalAt (B+B) (Z.D-V.D) := Z.Dr.sub (V.Dr.raise h)
  have hx := both_rat (G:=G) (W:=W) (S₀:=S₀) V.rr V.Dr ha hc
  have hh : 0 ≤ B := by
    obtain ⟨q,hq,hb,_⟩ := Z.Dr
    exact one_le_exp_iff.mp ((show (1:ℝ) ≤ q by exact_mod_cast hq).trans hb)
  exact (he.sub hx).raise (by linarith only [h,hh])

end DivisionPair

end DH
end FourTerm
