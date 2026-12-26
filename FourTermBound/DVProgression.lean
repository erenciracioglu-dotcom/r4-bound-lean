module

public import FourTermBound.DVDyadic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Dyadic

variable {D : ℕ} {S B : Finset (Pt D)} {q : Pt D → ℕ}

def sizes (B : Finset (Pt D)) (q : Pt D → ℕ) : Box where
  n := B.card
  H i := q (B.equivFin.symm i) / (D+1) + 1
  pos _ := Nat.succ_pos _

def digit (B : Finset (Pt D)) (u : Pt B.card) (v : Pt D) : ℤ :=
  if hv : v ∈ B then u (B.equivFin ⟨v,hv⟩) else 0

def embed (B : Finset (Pt D)) : Pt B.card →+ Pt D where
  toFun u := ∑ v ∈ B, digit B u v • v
  map_zero' := by simp [digit]
  map_add' x y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    simp [digit,hv,add_smul]

theorem embed_val (u : Pt B.card) (i : Fin D) :
    embed B u i = ∑ v ∈ B, digit B u v * v i := by
  change (∑ v ∈ B, digit B u v • v) i = _
  simp only [Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_id]

lemma Free.inj (h : Free B) : Function.Injective (embed B) := by
  intro x y he
  have e : relation B (fun v => digit B x v - digit B y v) := by
    intro i
    simp only [sub_mul,sum_sub_distrib,← embed_val,he,sub_self]
  funext j
  have he' := h.integer e (B.equivFin.symm j) (B.equivFin.symm j).property
  simpa [digit,(B.equivFin.symm j).property] using sub_eq_zero.mp he'

lemma sizes_card (B : Finset (Pt D)) (q : Pt D → ℕ) :
    (sizes B q).sites.card = ∏ v ∈ B, (q v / (D+1) + 1) := by
  rw [Box.card]
  change (∏ i : Fin B.card, (q (B.equivFin.symm i) / (D+1) + 1)) = _
  rw [← prod_attach B]
  exact Equiv.prod_comp B.equivFin.symm (fun v : B => (q v / (D+1) + 1))

theorem Extraction.many (h : Extraction S B q) :
    S.card ≤ (2*(D+1))^D * (sizes B q).sites.card := by
  rw [sizes_card]
  apply h.count.trans
  calc
    _ ≤ ∏ v ∈ B, (2*(D+1)) * (q v / (D+1)+1) := by
      apply prod_le_prod
      intro v _
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.lt_mul_div_succ _ (Nat.succ_pos D)).le
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by omega) h.free.size)

lemma digit_bounds {u : Pt B.card} (hu : u ∈ (sizes B q).sites) {v : Pt D} (hv : v ∈ B) :
    0 ≤ digit B u v ∧ digit B u v * ((D:ℤ)+1) ≤ (q v:ℤ) := by
  have hh := ((sizes B q).mem u).mp hu (B.equivFin ⟨v,hv⟩)
  simp only [sizes,Equiv.symm_apply_apply,Nat.cast_add,Nat.cast_one] at hh
  rw [digit,dite_eq_left hv]
  have ht : u (B.equivFin ⟨v,hv⟩) ≤ (↑(q v / (D+1)):ℤ) := by omega
  refine ⟨hh.1,(mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_⟩
  exact_mod_cast Nat.div_mul_le_self (q v) (D+1)

lemma Extraction.term (h : Extraction S B q) {L : Pt D →+ ℝ} {r : ℝ}
    (hl : ∀ x ∈ S, ∀ y ∈ S, |L x-L y| ≤ r)
    {u : Pt B.card} (hu : u ∈ (sizes B q).sites) (v : Pt D) (hv : v ∈ B) :
    |L (digit B u v • v)| ≤ r/(D+1) := by
  obtain ⟨x,hx,y,hy,he⟩ := h.diff v hv
  have he' : x-y = (q v:ℤ) • v := by
    funext i
    simpa only [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using he i
  have h₀ := hl _ hx _ hy
  rw [← map_sub,he',map_zsmul,zsmul_eq_mul,Int.cast_natCast,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (q v))] at h₀
  obtain ⟨hn,hm⟩ := digit_bounds hu hv
  rw [map_zsmul,zsmul_eq_mul,abs_mul,abs_of_nonneg (by exact_mod_cast hn : (0:ℝ) ≤ digit B u v),
    le_div_iff₀ (by positivity),mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm :
    (digit B u v:ℝ)*((D:ℝ)+1) ≤ (q v:ℝ)) (abs_nonneg _)).trans h₀

theorem Extraction.test (h : Extraction S B q) {L : Pt D →+ ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hl : ∀ x ∈ S, ∀ y ∈ S, |L x-L y| ≤ r)
    {u : Pt B.card} (hu : u ∈ (sizes B q).sites) : |L (embed B u)| ≤ r := by
  change |L (∑ v ∈ B, digit B u v • v)| ≤ r
  rw [map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (h.term hl hu))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm r]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (h.free.size.trans (Nat.le_succ _))) hr

end Dyadic
end FourTerm
