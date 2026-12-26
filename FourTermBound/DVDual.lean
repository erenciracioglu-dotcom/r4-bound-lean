module

public import FourTermBound.DVPairing

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

def Kills (q : ℕ) (J : Fin n → Pt m) (b : Pt n) :=
  ∀ i, (q:ℤ) ∣ pairing (column J i) b

lemma phase_test (hq : 0 < q) (J : Fin n → Pt m) (b z : Pt n) :
    (∑ x ∈ cube m q, phase q (pairing (linear J x - z) b)) =
      (if Kills q J b then ((q^m:ℕ):ℂ) else 0) * phase q (-pairing z b) := by
  have he : Matches q (fun i => pairing (column J i) b) 0 ↔ Kills q J b :=
    Matches.zero_iff
  rw [← he,← phase_sum hq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [pairing_sub,pairing_column,sub_eq_add_neg]
  simp only [phase,Int.cast_add,add_div,wave.add]

theorem separate (hq : 0 < q) {J : Fin n → Pt m} {z : Pt n}
    (h : ¬ ∃ x, Matches q (linear J x) z) :
    ∃ b, Kills q J b ∧ ¬ (q:ℤ) ∣ pairing z b := by
  by_contra! no
  have hz : (∑ b ∈ cube n q, ∑ x ∈ cube m q,
      phase q (pairing (linear J x - z) b)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [phase_sum hq,ite_eq_right]
    intro ht
    exact h ⟨x,Matches.zero_iff.mp ht⟩
  have hs : (∑ b ∈ cube n q, ∑ x ∈ cube m q,
      phase q (pairing (linear J x - z) b)) =
      (((cube n q).filter (Kills q J)).card:ℂ) * ((q^m:ℕ):ℂ) := by
    rw [← nsmul_eq_mul,← sum_const, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    rw [phase_test hq]
    split
    · next hi => rw [phase_one hq (dvd_neg.mpr (no b hi)),mul_one]
    · rw [zero_mul]
  have hp : 0 < ((cube n q).filter (Kills q J)).card := by
    apply card_pos.mpr
    exact ⟨0,mem_filter.mpr ⟨cube_mem.mpr fun _ => by simp [hq],fun _ => by simp [pairing]⟩⟩
  rw [hs] at hz
  exact (mul_ne_zero (by exact_mod_cast hp.ne') (by exact_mod_cast (pow_pos hq m).ne')) hz

end CY
end FourTerm
