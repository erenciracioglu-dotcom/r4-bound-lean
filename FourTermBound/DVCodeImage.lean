module

public import FourTermBound.DVCodeLinear
public import FourTermBound.DVWordFaces
public import FourTermBound.DVDeckHit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


variable {χ : Type} [Fintype γ] {S : RealAxes W γ} {M : Matrix γ γ ℝ}

namespace Code
variable (K : Code S M χ) {α ι σ : Type} [Fintype α] [Fintype ι]

open FiberSum.Split FiberSum.Split.Whole
open scoped ENNReal
variable [DecidableEq γ]

omit [Fintype α] in
lemma image_eq (R : Matrix α ι ℤ) (v : ι → Vec d)
    (words : σ → ι → χ → ℤ) (s : σ) (b : α × γ → ℤ) (r : α) :
    (fun i => imagePoint R M (insideAt S v) (K.offset words) s b (r,i)) =
      K.base (sendR R v r) (sendZ R (words s) r) (fun i => b (r,i)) := by
  let V := insideAt S v + K.offset words s
  funext i
  change M.mulVec (lift (fun k => b (r,k))) i +
    Block.take ((real (Block.wide γ R)).mulVec V) i r = _
  rw [Block.take_real,base,Pi.add_apply,sendR,sendZ,← K.read_offset]
  congr 1
  exact (readR_at (R r) (fun k => S.coords (v k)+K.drift (lift (words s k))) i).symm

omit [DecidableEq γ] in
lemma mask_read (X : Table n j) (v : Mono n → Vec d)
    (z : Mono n → χ → ℤ) (b : Pos j → γ → ℤ) (t : Face j) :
    readR (weights t) (fun r => K.base (sendR (quadratics X) v r)
      (sendZ (quadratics X) z r) (b r)) =
      K.base (readR (whenAt X t) v) (readZ (whenAt X t) z) (readZ (weights t) b) := by
  rw [K.read_base,sentR,sentZ]

lemma from_solution (X : Table n j) (v : Mono n → Vec d)
    (words : σ → Mono n → χ → ℤ) (s : σ) (b : Pos j × γ → ℤ)
    {x : Mono n → γ → ℝ}
    (he : ∀ i, (real (quadratics X)).mulVec (fun m => x m i) =
        Block.take (imagePoint (quadratics X) M (insideAt S v) (K.offset words) s b) i)
    (t : Face j) :
    K.base (readR (whenAt X t) v) (readZ (whenAt X t) (words s))
      (readZ (weights t) (Function.curry b)) =
        readR (whenAt X t) x := by
  have hm : (fun r => K.base (sendR (quadratics X) v r)
      (sendZ (quadratics X) (words s) r) ((Function.curry b) r)) =
        sendR (quadratics X) x := by
    funext r i
    rw [sendR_at,he]
    exact congrFun (K.image_eq (quadratics X) v words s b r).symm i
  rw [← K.mask_read,hm,sentR]

end Code
end DL
end FourTerm
