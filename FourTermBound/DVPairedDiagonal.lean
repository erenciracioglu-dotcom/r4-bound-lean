module

public import FourTermBound.DVPairedSystems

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

open Cluster
def diagonalRows (d : ℕ) : System d d :=
  univ.image fun i => ((full d).M i,-(full d).M i)

lemma diagonal_zero (x y : Vec d) :
    vanishes (diagonalRows d) (x,y) ↔ x = y := by
  have he (i : Fin d) : rowValue (-(full d).M i) y = -y i := by
    rw [← full_row i y]
    simp only [rowValue,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]
  constructor
  · intro h
    ext i
    have hh : rowValue ((full d).M i) x + rowValue (-(full d).M i) y = 0 :=
      h ((full d).M i,-(full d).M i) (mem_image_of_mem (s:=univ)
        (fun j : Fin d => ((full d).M j,-(full d).M j)) (mem_univ i))
    rw [he,full_row,← sub_eq_add_neg] at hh
    exact sub_eq_zero.mp hh
  rintro rfl r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  simp only [he,full_row,add_neg_cancel]

lemma diagonal_height (hl : 0 ≤ L) : lowRows (diagonalRows d) L := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  have hu : smallRow ((full d).M i) (exp L) := Frame.start_good hl i
  exact ⟨hu,fun j => by simpa only [Pi.neg_apply,Int.cast_neg,abs_neg] using hu j⟩

def reflectedPairs (G : Law d k) (g : Orbit n d k) : Pairs n d k d :=
  ⟨full k,negative G,direction g,fun x => 0 - (principal g x).2,
    pure_zero.sub (Pure.of_principal g),fun _ => diagonalRows d⟩

lemma reflected_valid (g : Orbit n d k) (hf : Data F b) (hl : 3*b ≤ L) :
    (reflectedPairs F.G g).Valid F.G L := by
  have hp : 0 ≤ L := by linarith only [hf.large,hl]
  have he := law_height hf hl
  refine ⟨Frame.start_good hp,he,he.negative,fun _ _ => diagonal_height hp,?_⟩
  rintro i _ ⟨x,y⟩ ⟨x',y'⟩ hx hy
  have ha := (diagonal_zero x y).mp hx
  have hc := (diagonal_zero x' y').mp hy
  simp only [joint,reflectedPairs,rows_identity,negative.cross,ha,hc,add_neg_cancel,Pi.zero_apply]

end DH
end FourTerm
