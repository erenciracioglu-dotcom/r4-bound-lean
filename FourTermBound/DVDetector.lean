module

public import FourTermBound.DVProbeMatrix
public import FourTermBound.DVEvalRank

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

open MvPolynomial

def polyRow (a : Pt n) : MvPolynomial (Fin n) ℤ := ∑ i, C (a i) * X i

lemma row_degree (a : Pt n) : (polyRow a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])

lemma eval_row (a z : Pt n) : eval z (polyRow a) = pairing a z := by
  simp [polyRow,pairing]

def detectorPoly (p : ℕ) (A B : Fin m → Pt n) (u : Pt m) :=
  ∏ i, ((polyRow (B i))^(p-1) - (polyRow (A i) + C (u i) * polyRow (B i))^(p-1))

theorem detector_degree (p : ℕ) (A B : Fin m → Pt n) (u : Pt m) :
    (detectorPoly p A B u).totalDegree ≤ m*(p-1) := by
  unfold detectorPoly
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (show (∑ _ : Fin m, (p-1)) ≤ m*(p-1) by simp)
  apply sum_le_sum
  intro i _
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (row_degree _)).trans (by simp))
  · have hd := (totalDegree_add (polyRow (A i)) (C (u i) * polyRow (B i))).trans
      (max_le (row_degree _) ((totalDegree_mul _ _).trans
        (by rw [totalDegree_C,zero_add]; exact row_degree _)))
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hd).trans (by simp))

lemma eval_detector (p : ℕ) (A B : Fin m → Pt n) (z : Pt n) (u : Pt m) :
    eval z (detectorPoly p A B u) =
      detector p (fun i => pairing (A i) z) (fun i => pairing (B i) z) u := by
  simp [detectorPoly,detector,probe,eval_row]

theorem digit_rank (hp : p.Prime) (e : ℕ) (A B : Fin m → Pt n) :
    (values p e 0 A B).card ≤ (m*(p-1)+1)^n := by
  let V := values p e 0 A B
  have hh (u : V) := mem_filter.mp u.property
  choose z x hx h using fun u : V => (hh u).2
  rw [← Fintype.card_coe]
  apply eval_rank (fun u : V => detectorPoly p A B u.val) z (fun _ => detector_degree _ _ _ _)
  simp_rw [eval_detector]
  apply detector_det hp (fun u i => pairing (A i) (z u)) (fun u i => pairing (B i) (z u))
    (fun u : V => u.val) x (e:=e) (fun u => by simpa only [Nat.zero_add,pow_one] using hx u)
    (fun u => by simpa only [Nat.zero_add,pow_one] using (hh u).1) Subtype.val_injective
  intro i t
  simpa only [pow_zero,one_mul] using h i t

end CY
end FourTerm
