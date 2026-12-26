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

namespace Catalogue
open Stacked

def tuples {α : Type} (d : ℕ) (s : Finset α) : Finset (Fin d → α) :=
  Fintype.piFinset fun _ => s

lemma tuples_mem {α : Type} {s : Finset α} {v : Fin d → α} :
    v ∈ tuples d s ↔ ∀ i, v i ∈ s := Fintype.mem_piFinset

lemma tuples_card {α : Type} (d : ℕ) {s : Finset α} (h : (s.card:ℝ) ≤ exp L) :
    ((tuples d s).card:ℝ) ≤ exp (d*L) := by
  rw [tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,
    exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

def vectors (d : ℕ) (L : ℝ) : Finset (Pt d) := tuples d (band ⌊exp L⌋₊)

lemma vectors_mem {v : Pt d} (h : smallRow v (exp L)) : v ∈ vectors d L := by
  apply tuples_mem.mpr
  intro i
  rw [in_band]
  have hi : ((v i).natAbs:ℝ) ≤ exp L := by simpa using h i
  have ha := Nat.le_floor hi
  rw [← Int.natCast_natAbs]
  exact_mod_cast ha

lemma vectors_card (d : ℕ) (hl : 1 ≤ L) :
    ((vectors d L).card:ℝ) ≤ exp (d*(3*L)) := by
  apply tuples_card
  rw [band_size,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have h : 3 ≤ exp (2*L) := by linarith only [add_one_le_exp (2*L),hl]
  rw [show 3*L = 2*L+L by ring,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  linarith only [Nat.floor_le (exp_pos L).le,add_one_le_exp L,hl]

abbrev Code (d f : ℕ) := Fin (d+f) → Eqn d f

def single (d f : ℕ) (L : ℝ) : Finset (Code d f) :=
  tuples (d+f) (vectors d L ×ˢ vectors f L)

def book (d f k : ℕ) (L : ℝ) := tuples k (single d f L)

def price (d f k : ℕ) (L : ℝ) := (k:ℝ)*((d:ℝ)+f)^2*(3*L)

lemma book_card (d f k : ℕ) (hl : 1 ≤ L) : ((book d f k L).card:ℝ) ≤ exp (price d f k L) := by
  have h : ((vectors d L ×ˢ vectors f L).card:ℝ) ≤ exp (d*(3*L)+f*(3*L)) := by
    rw [card_product,Nat.cast_mul,exp_add]
    exact mul_le_mul (vectors_card d hl) (vectors_card f hl) (Nat.cast_nonneg _) (exp_pos _).le
  have he := tuples_card k (tuples_card (d+f) h)
  rw [Nat.cast_add] at he
  rw [show price d f k L = (k:ℝ)*(((d:ℝ)+f)*(d*(3*L)+f*(3*L))) by unfold price; ring]
  exact he

end Catalogue

end DH
end FourTerm
