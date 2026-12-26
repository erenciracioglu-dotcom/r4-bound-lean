module

public import FourTermBound.DVDEForms
public import FourTermBound.DVDEPieceSizes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {X : Pt I.n → Vec d} {Z : Pt I.n → ℝ}

variable {g : Orbit I.n d k}

open Control
namespace Pieces
variable (C : Pieces I G X Z L) {z w : Pt I.n} {p' : Vec d}

variable {B : ℕ}

def space (I : Box) (L : ℝ) : Forms I.n :=
  univ.image fun i => fun z : Pt I.n => (z i:ℝ)/(8*exp L*I.H i)

def residue (n B : ℕ) : Forms n :=
  univ.image fun i => fun z : Pt n => (z i:ℝ)/B

def rising (Q : Line n d) (B : ℕ) : Forms n :=
  univ.image fun i => fun z : Pt n => Q z i / B

def args (q : ℕ) : Forms I.n :=
  space I L ∪ residue I.n (C.D*(q*C.D)) ∪ rising C.K (q*C.D) ∪
    {fun z => C.c z / q}

lemma args_affine (q : ℕ) : LinearForms (C.args q) := by
  apply LinearForms.union
  · apply LinearForms.union
    · apply LinearForms.union
      · apply LinearForms.image
        intro i
        simpa only [div_eq_mul_inv] using (Affine.coord (n:=I.n) i).mul_right
          (8*exp L*(I.H i:ℝ))⁻¹
      apply LinearForms.image
      intro i
      simp only [div_eq_mul_inv]
      exact (Affine.coord i).mul_right _
    apply LinearForms.image
    intro i
    simp only [div_eq_mul_inv]
    exact (line_affine C.K i).mul_right _
  intro f hf
  obtain rfl := mem_singleton.mp hf
  simp only [div_eq_mul_inv]
  exact C.aff.mul_right _

lemma args_size (q : ℕ) : (C.args q).card ≤ I.n+I.n+d+1 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ (card_singleton _).le
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
  exact card_image_le.trans (by simp)

lemma res_match (hB : 0 < B) (he : B*r < 1)
    (h : Together (residue I.n B) r z w) : Matches B z w :=
  fun i => unscale_int hB he (h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

lemma rise_close {Q : Line I.n d} (hB : 0 < B)
    (h : Together (rising Q B) r z w) :
    ∃ M, Whole B M ∧ Bounded (Q z-Q w-M) (B*r) := by
  have he (i : Fin d) : ModSmall B (B*r) (Q z i-Q w i) :=
    unscale_mod hB (h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  choose M hM hm using he
  exact ⟨M,hM,hm⟩

end Pieces

end DE
end FourTerm
