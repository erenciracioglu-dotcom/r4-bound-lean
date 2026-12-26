module

public import FourTermBound.DVDDTarget
public import FourTermBound.DVDirectLaw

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

open DH DH.Block
namespace Split
variable (G : Law d 1) (W : Law f 1)

def unstack (d f : ℕ) (p : Pt (d+f)) : Eqn d f :=
  (read (first d f) p,read (second d f) p)

def rows (d f : ℕ) (R : Finset (Pt (d+f))) : System d f := R.image (unstack d f)

variable {R : Finset (Pt (d+f))}
lemma rows_low (h : ∀ p ∈ R, smallRow p (exp L)) : lowRows (rows d f R) L := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  exact ⟨fun i => h p hp (first d f i),fun i => h p hp (second d f i)⟩

lemma null (x : Vec (d+f)) :
    vanishes (rows d f R) (pair x) ↔ x ∈ Signal.nullspace R := by
  change vanishes _ _ ↔ ∀ p ∈ R, rowValue p x = 0
  simp only [vanishes,rows,forall_mem_image,unstack,rowValue,Fin.sum_univ_add]
  rfl

variable {X : Line J.n d} {Y : Line J.n f} {Z : Pt J.n → ℝ} {A : Law (d+f) 1}
  (H : Output J A (Stacked.stack X Y) Z L)

def division : DivisionPair J d f L :=
  ⟨Stacked.takeLine (first d f) H.E,Stacked.takeLine (first d f) H.A,
    Stacked.takeLine (second d f) H.E,Stacked.takeLine (second d f) H.A,
    Stacked.take_slow _ H.es,Stacked.take_rat _ H.ar,
    Stacked.take_slow _ H.es,Stacked.take_rat _ H.ar⟩

lemma fast_split (y : Pt J.n) :
    pair (Stacked.stack X Y y-H.E y-H.A y) = (division H).fast X Y y := by
  change pair (Fin.append (X y) (Y y))-pair (H.E y)-pair (H.A y) = _
  rw [recover]
  rfl

lemma fits : (division H).Fits (rows d f H.R) X Y := by
  intro y
  rw [← fast_split]
  exact (null _).mpr (H.fits _)

end Split

end DD
end FourTerm
