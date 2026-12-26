module

public import FourTermBound.DVPackTable

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {β : Type} (G : Blocks n m l)
variable (V : Progressions n)

variable (S₀ : Fin m → ℝ) (w : Fin n → Residue j q)
  (z : Fin m → Pos j → ℤ)

def literal (S : ℝ) (z : Pos j → ℤ) (v : Batch j l) :=
  if poly v = z then (S:ℂ)^Fintype.card (Pos j) else 0

def congruent (q : ℕ) (Y : Table n j) : Fin n → Residue j q := fun t => reduce q (Y t)

def outputs (Y : Table n j) := ∏ i, literal (S₀ i) (z i) (pack G Y i)

lemma exact_masks (Y : Table n j) :
    (∏ i, (mask (pack G w i)).weight (pack G Y i)) =
     if congruent q Y = w then 1 else 0 := by
  have hh (i) : tag q (pack G Y i) = pack G (congruent q Y) i := rfl
  simp only [mask_weight,hh]
  split
  next e => simp [e]
  next e =>
    have he : ∃ i, pack G (congruent q Y) i ≠ pack G w i := by
      by_contra! hn
      exact e (pack_injective G (funext hn))
    obtain ⟨i,hi⟩ := he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def factorAt (S : ℝ) (B : Block j l) (e : Tag j l q) :=
  value S B.all (mask e).weight poly

lemma block_probability (S : ℝ) (B : Block j l) (e : Tag j l q) (z : Pos j → ℤ) :
    cavg B.all (fun v => (mask e).weight v * literal S z v) =
      factorAt S B e z := by
  rw [factorAt,value,atom,← cavg.mul]
  apply cavg.congr
  intro v _
  unfold literal
  split <;> simp [mul_comm]

theorem assignment :
    cavg (cubes j V) (fun Y => if congruent q Y = w then outputs G S₀ z Y else 0) =
      ∏ i, factorAt (S₀ i) (unitBlock G V j i) (pack G w i) (z i) := by
  let f := fun i v => (mask (pack G w i)).weight v * literal (S₀ i) (z i) v
  have he := factor_tables G V f
  simp only [f,block_probability] at he
  apply Eq.trans _ he
  apply cavg.congr
  intro Y _
  rw [prod_mul_distrib,exact_masks,ite_mul,one_mul,zero_mul]
  rfl

end Series
end Cubes
end FourTerm
