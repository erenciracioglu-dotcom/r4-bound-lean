module

public import FourTermBound.DVLinearPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

def dotInt (p : Pt n) : Pt n →+ ℤ where
  toFun x := ∑ i, p i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

def slow (a : Vec n) (p : Pt n) (q : ℕ) :=
  form 0 (fun j => a j - (p j:ℝ)/q)

lemma decompose (c : ℝ) (a : Vec n) (p : Pt n) (q : ℕ) (x : Pt n) :
    form c a x = form c a 0 + slow a p q x + (dotInt p x:ℝ)/q := by
  simp only [slow,form,Pi.zero_apply,Int.cast_zero,mul_zero,sum_const_zero,add_zero,zero_add,
    dotInt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,
    sum_mul,sub_mul,sum_sub_distrib]
  rw [add_assoc,sub_add_eq_add_sub]
  have he : (∑ i, (p i:ℝ)*x i*(q:ℝ)⁻¹) = ∑ i, (p i:ℝ)*(q:ℝ)⁻¹*x i :=
    sum_congr rfl fun _ _ => by ring
  rw [he,add_sub_cancel_right]

lemma slow_bound {p : Pt J.n} (h : ∀ i, |a i - (p i:ℝ)/q| * J.H i ≤ exp (2*L))
    (x : Pt J.n) (hx : x ∈ J.sites) : |slow a p q x| ≤ J.n * exp (2*L) := by
  rw [slow,form,zero_add]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht (i : Fin J.n) : |(a i - (p i:ℝ)/q)*x i| ≤ exp (2*L) := by
    have hi := (J.mem x).mp hx i
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (x i:ℝ) by exact_mod_cast hi.1)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hi.2.le : (x i:ℝ) ≤ J.H i)
      (abs_nonneg _)).trans (h i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => ht i)

structure Parts (J : Box) (L : ℝ) (f : Pt J.n → ℝ) where
  q : ℕ
  pos : 0 < q
  cost : (q:ℝ) ≤ exp L
  num : Pt J.n →+ ℤ
  e : Pt J.n → ℝ
  aff : Affine e
  bound : ∀ x ∈ J.sites, |e x| ≤ J.n * exp (2*L)
  spec : ∀ x, f x = f 0 + e x + (num x:ℝ)/q

theorem parts (hf : Affine f) (h : Strong J L f) : Nonempty (Parts J L f) := by
  obtain ⟨c,a,rfl⟩ := hf
  obtain ⟨V,hv,hh⟩ := h
  let p : Pt J.n := fun i => nearest (V.step*a i)
  exact ⟨⟨V.step,V.positive,hv.step,dotInt p,slow a p V.step,⟨_,_,rfl⟩,
    slow_bound (precision hv hh),decompose _ _ _ _⟩⟩

lemma dummy (hL : 0 ≤ L) : Nonempty (Parts J L 0) :=
  ⟨⟨1,Nat.zero_lt_one,by simpa using one_le_exp hL,0,0,Affine.const _,
    by intro x _; simp only [Pi.zero_apply,abs_zero]; positivity,by simp⟩⟩

end Phase
end FourTerm
