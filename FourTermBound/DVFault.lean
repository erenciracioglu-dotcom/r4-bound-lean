module

public import FourTermBound.DVRatios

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

variable {l b r : ℕ} {R : Directions W (p^e) m} {U : Fin m → Pt (a+k)}

lemma Diagonal.possible (T : Diagonal R U l)
    {I : Fin l ↪ Fin m} {t : Pt D.m} {x : Pt l}
    (h : Bad (p^e) (R.J (t + T.move I x)) U (p^b * D.h^2) I) :
    Possible p e b (fun i => column (R.J t) (I i)) (fun i => times (D.h^2) (U (I i))) x := by
  obtain ⟨z,hz,hd⟩ := h
  refine ⟨z,x,Matches.same _ _,fun i => ⟨?_,?_⟩⟩
  · have he := pairing_mod (T.change I x t i) z
    have hz' := dvd_sub (hz (I i)) he
    rw [sub_sub_cancel,pairing_add,pairing_smul,Nat.cast_pow] at hz'
    exact hz'
  · simpa only [pairing_times,Nat.cast_mul,Nat.cast_pow,mul_assoc] using hd i

def fault (R : Directions W (p^e) m) (U : Fin m → Pt (a+k)) (b : ℕ) (I : Fin l ↪ Fin m)
    (t : Pt D.m) : ℝ :=
  if Bad (p^e) (R.J t) U (p^b * D.h^2) I then 1 else 0

lemma fault_nonneg (R : Directions W (p^e) m) (U : Fin m → Pt (a+k)) (b : ℕ)
    (I : Fin l ↪ Fin m) (t : Pt D.m) : 0 ≤ fault R U b I t := by
  unfold fault
  split <;> norm_num

lemma Diagonal.fault_bound (T : Diagonal R U (Dprime r))
    (hp : p.Prime) (hr : a+k ≤ r) (hrat : Ratios) (b : ℕ)
    (I : Fin (Dprime r) ↪ Fin m) :
    ((p:ℝ)^(b+1))^(2*quarter r) * avg (cube D.m (p^e)) (fault R U b I) ≤ 1 := by
  let S := cube (Dprime r) (p^(b+1))
  let V := cube D.m (p^e)
  have hc : Cyclic (p^e) (fault R U b I) := by
    intro x y h
    simp only [fault,R.periodic _ _ h]
  have he : avg V (fault R U b I) =
      avg V (fun t => avg S (fun x => fault R U b I (t + T.move I x))) := by
    rw [avg.commute]
    simp_rw [show ∀ x, avg V (fun t => fault R U b I (t + T.move I x)) =
      avg V (fault R U b I) from fun x => shift_avg (pow_pos hp.pos _) hc _]
    exact (avg.const (cube_nonempty _ (pow_pos hp.pos _)) _).symm
  rw [he,← avg.mul]
  apply avg.bound (cube_nonempty _ (pow_pos hp.pos _))
  intro t _
  apply le_trans _ (possible_bound hp hr hrat e b (fun i => column (R.J t) (I i))
    (fun i => times (D.h^2) (U (I i))))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avg.mono
  intro x _
  unfold fault
  split
  · next h => rw [ite_eq_left (T.possible h)]
  · split <;> norm_num

end CY
end FourTerm
