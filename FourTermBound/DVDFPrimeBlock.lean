module

public import FourTermBound.DVDFDirectionsPair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Mixing
variable {G Y : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup Y] [Fintype Y] {m p q : ℕ}

omit [Fintype G] in
lemma solve {d : ℕ} (hd : d.Coprime q) (h : ∀ b : G, q • b = 0) (a : G) :
    ∃ b, d • b = a := by
  have ht := Nat.gcd_eq_gcd_ab d q
  rw [hd.gcd_eq_one,Nat.cast_one] at ht
  have hu := congrArg (fun x : ℤ => x • a) ht
  rw [one_smul,add_smul,mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
    h,add_zero] at hu
  exact ⟨d.gcdA q • a,hu.symm⟩

omit [Fintype G] in
lemma prime_action (hp : Nat.Prime p) (h : ∀ b : G, (p^q) • b = 0) : Divisible G p := by
  have aux (j i : Fin p) (hj : i.val < j.val) (a : G) :
      ∃ b : G, j.val • b - i.val • b = a := by
    have hh : ¬p ∣ j.val - i.val := fun he =>
      (Nat.not_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt))
        (Nat.le_of_dvd (Nat.sub_pos_of_lt hj) he)
    obtain ⟨b,hb⟩ := solve (((hp.coprime_iff_not_dvd).mpr hh).symm.pow_right q) h a
    refine ⟨b,?_⟩
    have he : (j.val-i.val+i.val) • b = a+i.val • b := by rw [add_smul,hb]
    rw [Nat.sub_add_cancel hj.le] at he
    rw [he,add_sub_cancel_right]
  intro i j he a
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun hh => he (Fin.ext hh)) with ht | ht
  · exact aux j i ht a
  obtain ⟨b,hb⟩ := aux i j ht (-a)
  exact ⟨b,by rw [← neg_sub,hb,neg_neg]⟩

end DF.Mixing
end FourTerm
