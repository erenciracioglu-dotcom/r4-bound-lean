module

public import FourTermBound.DVDFRegister
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log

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

variable {Q d : ℕ}

def labels (Q : ℕ) := (Icc 1 Q).filter Nat.Prime

def powers (Q : ℕ) (i : labels Q) := (i:ℕ)^Nat.log (i:ℕ) Q

lemma prime (i : labels Q) : Nat.Prime i.val := (mem_filter.mp i.property).2

lemma le_bound (i : labels Q) : i.val ≤ Q :=
  (mem_Icc.mp (mem_filter.mp i.property).1).2

lemma count_labels (Q : ℕ) : Fintype.card (labels Q) ≤ Q := by
  rw [Fintype.card_coe]
  exact (card_filter_le _ _).trans (by simp)

lemma power_bound (i : labels Q) : powers Q i ≤ Q :=
  Nat.pow_log_le_self _ ((prime i).pos.trans_le (le_bound i)).ne'

lemma basic (Q : ℕ) : System (powers Q) := by
  constructor
  · intro i
    have ht : 1 ≤ Nat.log i.val Q :=
      Nat.le_log_of_pow_le (prime i).one_lt (by simpa using le_bound i)
    exact (prime i).two_le.trans (le_self_pow₀ (prime i).one_lt.le (by omega))
  intro i j hij
  exact (((Nat.coprime_primes (prime i) (prime j)).mpr
    (fun he => hij (Subtype.ext he))).pow_left _).pow_right _

def factors (Q d : ℕ) := univ.filter fun i : labels Q => i.val ∈ d.primeFactors

lemma factors_image (hd : 0 < d) (hq : d ≤ Q) :
    (factors Q d).image Subtype.val = d.primeFactors := by
  ext p
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2
  intro hi
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hi
  let i : labels Q := ⟨p,mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hp.pos,(Nat.le_of_dvd hd hp').trans hq⟩,hp⟩⟩
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

lemma factor_cover (hd : 0 < d) (hq : d ≤ Q) : d ∣ period (powers Q) (factors Q d) := by
  have he : d = ∏ i ∈ d.primeFactors, i^d.factorization i :=
    (Nat.prod_factorization_pow_eq_self hd.ne').symm
  rw [← factors_image hd hq,prod_image Subtype.val_injective.injOn] at he
  conv_lhs => rw [he]
  apply prod_dvd_prod_of_dvd
  intro i _
  exact Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le (prime i).one_lt
    ((Nat.le_of_dvd hd (Nat.ordProj_dvd d i.val)).trans hq))

lemma factor_count (hd : 0 < d) :
    2^(factors Q d).card ≤ d := by
  have ht : 2^d.primeFactors.card ≤ d := by
    rw [← prod_const]
    apply le_trans _ (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
    exact prod_le_prod fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (card_le_card_of_injOn (fun i : labels Q => i.val)
      (fun _ hi => (mem_filter.mp hi).2) Subtype.val_injective.injOn)) ht


end DF.Residues
end FourTerm
