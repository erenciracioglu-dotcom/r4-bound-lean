module

public import FourTermBound.DVTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DD
variable {J : Box} {f : Pt J.n → ℂ} {z : Pt J.n} {r C : ℝ}

lemma signed_move (hf : ∀ x, ‖f x‖ ≤ 1) (i : Fin J.n) (a : ℤ) :
    ‖cavg J.sites (fun x => f (x+a • axis i))-cavg J.sites f‖ ≤ 2*|(a:ℝ)|/J.H i := by
  by_cases h : 0 ≤ a
  · lift a to ℕ using h
    simpa using J.move_shift i a f hf
  let k := (-a).toNat
  have hk : a = -(k:ℤ) := by unfold k; omega
  rw [hk,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast,norm_sub_rev]
  have hh := J.move_shift i k (fun x => f (x+(-(k:ℤ)) • axis i)) fun _ => hf _
  simpa [add_assoc] using hh

lemma moves (hf : ∀ x, ‖f x‖ ≤ 1)
    (hz : ∀ i, |(z i:ℝ)| ≤ r*J.H i) (s : Finset (Fin J.n)) :
    ‖cavg J.sites (fun x => f (x+∑ i ∈ s, z i • axis i))-cavg J.sites f‖ ≤
      s.card*(2*r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let t := ∑ j ∈ s, z j • axis j
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((s.card:ℝ)*(2*r))]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (cavg J.sites fun x => f (x+t)) _).trans
    refine add_le_add ?_ ih
    have hh := signed_move (J:=J) (f:=fun x => f (x+t)) (fun _ => hf _) i (z i)
    simp only [add_assoc] at hh
    apply hh.trans
    rw [div_le_iff₀ (by exact_mod_cast J.pos i : 0 < (J.H i:ℝ)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz i) (by norm_num)

theorem translate (hc : 0 < C) (hf : ∀ x, ‖f x‖ ≤ C)
    (hz : ∀ i, |(z i:ℝ)| ≤ r*J.H i) :
    ‖cavg J.sites (fun x => f (x+z))-cavg J.sites f‖ ≤ J.n*(2*r)*C := by
  have hb (x) : ‖f x/(C:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (div_le_one hc).mpr (hf _)
  have hh := moves (J:=J) hb hz univ
  rw [← split_point z,card_univ,Fintype.card_fin] at hh
  simp only [div_eq_mul_inv,cavg.mul_right,← sub_mul,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hc] at hh
  rw [← div_eq_mul_inv] at hh
  exact (div_le_iff₀ hc).mp hh

end DD
end FourTerm
