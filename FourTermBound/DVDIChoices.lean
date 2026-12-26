module

public import FourTermBound.DVDIRetain
public import FourTermBound.DVLocalScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

def legal (b : ℝ) (I : Box) := univ.filter fun i : Key b I =>
  ∃ R : Candidate b I, R.key = i

def read (i : ↥(legal b I)) : Progressions I.n :=
  (show ∃ R : Candidate b I, R.key = i.val from (mem_filter.mp i.property).2).choose.inner

def choices (b : ℝ) (I : Box) := (legal b I).attach.image read

lemma choices_all {V : Progressions I.n} (hv : V ∈ choices b I) : Slice b I V := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact Candidate.inner_slice _

lemma Candidate.mem (R : Candidate b I) : R.inner ∈ choices b I := by
  let i : ↥(legal b I) := ⟨R.key,mem_filter.mpr ⟨mem_univ _,R,rfl⟩⟩
  have hi : ∃ W : Candidate b I, W.key = i.val := (mem_filter.mp i.property).2
  exact mem_image.mpr ⟨i,mem_attach _ _,hi.choose.same hi.choose_spec⟩

lemma slots_bound (hb : 100 ≤ b) : (slots b:ℝ) ≤ exp (2*b) := by
  have he := Nat.ceil_lt_add_one (exp_pos b).le
  have hh : 3 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  rw [slots,Nat.cast_add,Nat.cast_one,two_mul,exp_add]
  nlinarith only [he,hh]

lemma choices_count (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) :
    ((choices b I).card:ℝ) ≤ exp (b^3) := by
  have hl : (choices b I).card ≤ Fintype.card (Key b I) := by
    apply card_image_le.trans
    rw [card_attach]
    exact card_le_univ _
  apply (Nat.cast_le.mpr hl).trans
  simp only [Key,Symbol,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow]
  have hs := slots_bound hb
  have he : (slots b:ℝ)*((slots b:ℝ)*slots b) ≤ exp (2*b)*(exp (2*b)*exp (2*b)) := by
    gcongr
  apply (mul_le_mul hs (pow_le_pow_left₀ (by positivity) he I.n)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
  have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ b by linarith only [hb])
  linarith only [hh,power_step hb (by decide : 2 < 3),hb,
    le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (2:ℕ) ≠ 0)]

end DI
end FourTerm
