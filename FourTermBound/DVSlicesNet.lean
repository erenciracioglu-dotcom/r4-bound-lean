module

public import FourTermBound.DVMixedKey

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
open Grid DI
variable {I : Box} {b t δ : ℝ} {V : Progressions I.n}

def validKeys (b : ℝ) (I : Box) := univ.filter fun i : Key (3*b) I =>
  ∃ R : SliceData b I, R.key = i

def inside (i : ↥(validKeys b I)) : Progressions I.n :=
  (show ∃ R : SliceData b I, R.key = i.val from (mem_filter.mp i.property).2).choose.inner

def net (b : ℝ) (I : Box) := (validKeys b I).attach.image inside

lemma net_all {V : Progressions I.n} (hv : V ∈ net b I) : Slice b I V := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact SliceData.inner_slice _

lemma SliceData.mem (R : SliceData b I) : R.inner ∈ net b I := by
  let i : ↥(validKeys b I) := ⟨R.key,mem_filter.mpr ⟨mem_univ _,R,rfl⟩⟩
  have hi : ∃ W : SliceData b I, W.key = i.val := (mem_filter.mp i.property).2
  exact mem_image.mpr ⟨i,mem_attach _ _,hi.choose.same hi.choose_spec⟩

lemma net_count (hb : 100 ≤ b) :
    ((net b I).card:ℝ) ≤ exp ((6+18*I.n)*b) := by
  have hl : (net b I).card ≤ Fintype.card (Key (3*b) I) := by
    apply card_image_le.trans
    rw [card_attach]
    exact card_le_univ _
  apply (Nat.cast_le.mpr hl).trans
  simp only [Key,Symbol,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow]
  have hs := slots_bound (by linarith only [hb] : 100 ≤ 3*b)
  have he : (slots (3*b):ℝ)*((slots (3*b):ℝ)*slots (3*b)) ≤ exp (2*(3*b))*(exp (2*(3*b))*exp (2*(3*b))) := by
    gcongr
  apply (mul_le_mul hs (pow_le_pow_left₀ (by positivity) he I.n)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

lemma SliceData.mass (R : SliceData b I) (hn : (I.n:ℝ) ≤ b) :
    (1-exp (-(b/100))/2)*R.V.support.card ≤ (R.inner.support.card:ℝ) := by
  have hr := loss_small R.big
  have hp : 0 ≤ 1-lossRate b := by linarith only [hr]
  have ha := prod_le_prod₀ (s:=univ)
    (fun i _ => mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) (R.V.len i)))
    (fun i _ => R.retain i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at ha
  have hh := one_add_mul_le_pow (show -2 ≤ -lossRate b by linarith only [hr]) I.n
  rw [← sub_eq_add_neg] at hh
  have hl := mul_le_mul_of_nonneg_right hn (show 0 ≤ lossRate b from (exp_pos _).le)
  rw [support_card,support_card]
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  linarith only [hh,hl,loss_budget R.big]


theorem net_covers (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hv : Slice (b/100) I V) :
    ∃ W ∈ net b I, W.support ⊆ V.support ∧
      (1-exp (-(b/100))/2)*V.support.card ≤ (W.support.card:ℝ) := by
  let R : SliceData b I := ⟨V,hv,hb⟩
  exact ⟨R.inner,R.mem,R.subset,R.mass hn⟩

end DP
end FourTerm
