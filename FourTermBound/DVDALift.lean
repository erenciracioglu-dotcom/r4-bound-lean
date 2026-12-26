module

public import FourTermBound.DVDAInterval

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

abbrev PairInt (n : ℕ) := Pt n × Pt n

def reduction (I : Box) : PairInt I.n →+ Padded I × Padded I where
  toFun p := (pad I p.1, pad I p.2)
  map_zero' := by simp
  map_add' x y := by simp

def rep (I : Box) (x : Padded I × Padded I) := (take I x.1,take I x.2)

lemma rep_id (I : Box) (x : Padded I × Padded I) : reduction I (rep I x) = x :=
  Prod.ext (project _ _) (project _ _)

lemma size (I : Box) (A : Finset (Padded I × Padded I)) :
    (A.image (rep I)).card = A.card :=
  card_image_of_injective _ (Function.LeftInverse.injective (rep_id I))

def Tiny (I : Box) (m : ℕ) (p : PairInt I.n) :=
  (∀ i, |p.1 i| < m*(I.H i:ℤ)) ∧ (∀ i, |p.2 i| < m*(I.H i:ℤ))

def Local (I : Box) (S : Finset (PairInt I.n)) :=
  ∀ p ∈ S, ∀ q ∈ S, Tiny I 1 (p-q)

lemma local_rep (ha : ∀ x ∈ A, ∀ y ∈ A, tile I x = tile I y) :
    Local I (A.image (rep I)) := by
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  have h := ha x hx y hy
  simp only [Tiny,rep,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Nat.cast_one,one_mul]
  exact ⟨cell_close (congrArg Prod.fst h),cell_close (congrArg Prod.snd h)⟩

end DG.Model
end FourTerm
