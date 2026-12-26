module

public import FourTermBound.DVCorrectionChange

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


abbrev Twin (d f : ℕ) := Vec d × Vec f

def pairCorrection (S₀ : DK.Frame k) (G : Law d k) (W : Law f k)
    (e u r : Twin d f) :=
  rowsMap S₀ (correction G e.1 u.1 r.1) + correction W e.2 u.2 r.2

lemma pairCorrection.change (S₀ : DK.Frame k) (G : Law d k) (W : Law f k)
    (e u r a b : Twin d f) :
    pairCorrection S₀ G W (e+a) (u-a-b) (r+b) =
      pairCorrection S₀ G W e u r + joint S₀ G W a e + joint S₀ G W r b +
        joint S₀ G W a u + joint S₀ G W u b - joint S₀ G W a b := by
  simp only [pairCorrection,joint,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,correction.change,map_add,map_sub]
  abel

lemma shifted_residual {e u r a c : Twin d f} {x z E D : Vec k} {i : Fin k}
    (ha : joint S₀ G W a u i = 0) (hb : joint S₀ G W u c i = 0)
    (hc : joint S₀ G W a c i = 0)
    (he : (rowsMap S₀ x + z - pairCorrection S₀ G W e u r) i = E i + D i) :
    (rowsMap S₀ x + z - pairCorrection S₀ G W (e+a) (u-a-c) (r+c)) i =
      (E-joint S₀ G W a e) i + (D-joint S₀ G W r c) i := by
  rw [pairCorrection.change]
  simp only [Pi.add_apply,Pi.sub_apply,ha,hb,hc] at he ⊢
  linarith only [he]

lemma projection {e u r : Twin d f} {x z E D : Vec k} {i : Fin k}
    (he : (rowsMap S₀ x + z - pairCorrection S₀ G W e u r) i = E i + D i) :
    rowValue (S₀.M i) (x - correction G e.1 u.1 r.1) =
      E i + (correction W e.2 u.2 r.2 - z) i + D i := by
  change rowsMap S₀ (x - correction G e.1 u.1 r.1) i = _
  simp only [pairCorrection,Pi.add_apply,Pi.sub_apply,map_sub] at he ⊢
  linarith only [he]

end DH
end FourTerm
