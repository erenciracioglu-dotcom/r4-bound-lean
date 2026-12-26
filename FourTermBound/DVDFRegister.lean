module

public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

/-- A family of mutually coprime moduli, one per label. -/
structure System (L : β → ℕ) : Prop where
  large : ∀ i, 2 ≤ L i
  cop : ∀ i j, i ≠ j → (L i).Coprime (L j)

def period (L : β → ℕ) (t : Finset β) := ∏ i ∈ t, L i

def observation (L : β → ℕ) (x : Pt n) (i : β) := rems (L i) x

def Encodes (L : β → ℕ) (t : Finset β) (w : β → Pt n) (p : Pt n) :=
  ∀ i ∈ t, observation L p i = w i

omit [DecidableEq β] in
lemma System.pos (h : System L) (i : β) : 0 < L i := lt_of_lt_of_le (by decide) (h.large _)

omit [DecidableEq β] in
lemma System.period_pos (h : System L) (t : Finset β) : 0 < period L t :=
  prod_pos fun i _ => h.pos i

omit [DecidableEq β] in
lemma System.coprime (h : System L) (ht : i ∉ t) : (L i).Coprime (period L t) :=
  Nat.Coprime.prod_right fun j hj => h.cop i j (fun he => ht (he ▸ hj))

omit [DecidableEq β] in
lemma System.disjoint (h : System L) (ht : Disjoint t u) :
    (period L t).Coprime (period L u) :=
  Nat.Coprime.prod_left fun _ hi => h.coprime (disjoint_left.mp ht hi)

omit [DecidableEq β] in
lemma System.away (h : System L) (ht : (period L t).Coprime (period L u)) :
    Disjoint t u := by
  apply disjoint_left.mpr
  intro i hi hj
  have hh : (L i).Coprime (L i) := (ht.of_dvd_left (dvd_prod_of_mem L hi)).of_dvd_right
    (dvd_prod_of_mem L hj)
  have he := hh.gcd_eq_one
  rw [Nat.gcd_self] at he
  have := h.large i
  omega

omit [DecidableEq β] in
lemma merge_match (hc : D.Coprime q) (hd : Matches D p o) (hq : Matches q p o) :
    Matches (D*q) p o := by
  intro i
  rw [Nat.cast_mul]
  exact hc.isCoprime.mul_dvd (hd i) (hq i)

lemma System.recognize (h : System L) (hw : Encodes L t w p) :
    Encodes L t w x ↔ Matches (period L t) x p := by
  constructor
  · intro hx
    induction t using Finset.induction_on with
    | empty => simp [period,Matches]
    | @insert i t hi ih =>
      rw [period,prod_insert hi]
      exact merge_match (h.coprime hi) ((matches_iff _ _ _).mpr
        ((hx i (mem_insert_self _ _)).trans (hw i (mem_insert_self _ _)).symm))
        (ih (fun j hj => hw _ (mem_insert_of_mem hj)) (fun j hj => hx _ (mem_insert_of_mem hj)))
  intro hx i hi
  exact ((matches_iff _ _ _).mp (hx.mod (dvd_prod_of_mem L hi))).trans (hw i hi)


end DF.Residues
end FourTerm
