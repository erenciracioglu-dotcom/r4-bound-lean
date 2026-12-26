module

public import FourTermBound.DVFault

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

variable {l b r : ℕ} {R : Directions W (p^e) m} {U : Fin m → Pt (a+k)} {A : Fin k → Pt a}

lemma event_bound (hp : p.Prime) (ha : 0 < a) (hr : Rich (p^e) l A U)
    (R : Directions W (p^e) m) (b : ℕ) (t : Pt D.m) :
    event (R.cost A) (b+1) t ≤ ∑ I : Fin l ↪ Fin m, fault R U b I t := by
  unfold event indicator
  split
  · next h =>
    obtain ⟨I,hI⟩ := large_support hp ha hr (J:=R.J t) (h:=D.h) (b:=b) h
    apply le_trans _ (single_le_sum (f:=fun I => fault R U b I t)
      (fun _ _ => fault_nonneg _ _ _ _ _) (mem_univ I))
    rw [fault,ite_eq_left hI]
  · exact sum_nonneg fun _ _ => fault_nonneg _ _ _ _ _

lemma embedding_bound (hl : 0 < l) (hm : m ≤ l) (d : ℕ) :
    Fintype.card (Fin d ↪ Fin m) ≤ l^(2*d) := by
  have hc : Fintype.card (Fin d ↪ Fin m) ≤ Fintype.card (Fin d → Fin m) :=
    Fintype.card_le_of_injective (fun i => i.toFun)
      (fun i j h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  exact hc.trans ((Nat.pow_le_pow_left hm d).trans (Nat.pow_le_pow_right hl (by omega)))

theorem Diagonal.tail (T : Diagonal R U (Dprime r))
    (hp : p.Prime) (ha : 0 < a) (hr : a+k ≤ r) (hm : m ≤ Sstar a r)
    (hrich : Rich (p^e) (Dprime r) A U) (hrat : Ratios) :
    Tail (cube D.m (p^e)) p a r (R.cost A) := by
  intro b hb
  cases b with
  | zero => contradiction
  | succ b =>
    apply (mul_le_mul_of_nonneg_left
      (avg.mono (s:=cube D.m (p^e)) (fun t _ => event_bound hp ha hrich R b t))
      (by positivity : 0 ≤ ((p:ℝ)^(b+1))^(2*quarter r))).trans
    rw [← avg.commute_sum univ (cube D.m (p^e)) (fun I t => fault R U b I t),mul_sum]
    apply (sum_le_sum (fun I _ => T.fault_bound hp hr hrat b I)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    have h₀ : 0 < r := ha.trans_le ((Nat.le_add_right a k).trans hr)
    exact_mod_cast embedding_bound (by unfold Sstar Dprime; positivity) hm (Dprime r)

end CY
end FourTerm
