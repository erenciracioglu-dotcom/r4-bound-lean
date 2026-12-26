module

public import FourTermBound.DVDASeparateInt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

variable [DecidableEq G] {b : ℝ} {f : G →+ ℝ} {j k : ℤ}
attribute [local irreducible] npowRec

def space (S : Finset G) := 6 • S - 6 • S
def order (S : Finset G) := 16 * (space S).card

lemma space_ne (hs : S.Nonempty) : (space S).Nonempty := hs.nsmul.sub hs.nsmul

lemma order_pos (hs : S.Nonempty) : 0 < order S :=
  Nat.mul_pos (by decide) (card_pos.mpr (space_ne hs))

lemma diff_in (hx : x ∈ S) (hy : y ∈ S) : x-y ∈ space S := by
  have hm : (5:ℕ) • x ∈ 5 • S := nsmul_mem_nsmul hx
  unfold space
  rw [show (6:ℕ) = 5+1 from rfl,succ_nsmul]
  exact Finset.mem_sub.mpr ⟨_,Finset.mem_add.mpr ⟨_,hm,_,hx,rfl⟩,
    _,Finset.mem_add.mpr ⟨_,hm,_,hy,rfl⟩,by abel⟩

lemma order_ge (hs : S.Nonempty) : S.card ≤ order S := by
  obtain ⟨x,hx⟩ := hs
  have hh : S.card ≤ (space S).card :=
    card_le_card_of_injOn (fun y => y-x) (fun _ hy => diff_in hy hx)
      (fun _ _ _ _ he => sub_left_injective he)
  unfold order
  omega

lemma relation_in (hx : x ∈ 2 • S - 2 • S) (hy : y ∈ 2 • S - 2 • S)
    (hz : z ∈ 2 • S - 2 • S) : x+y-z ∈ space S := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_sub.mp hy
  obtain ⟨e,he,g,hg,rfl⟩ := Finset.mem_sub.mp hz
  have h (x y z) (hx : x ∈ 2 • S) (hy : y ∈ 2 • S) (hz : z ∈ 2 • S) :
      x+y+z ∈ 6 • S := by
    rw [show (6:ℕ) = 2+2+2 by decide,add_nsmul,add_nsmul]
    exact Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨_,hx,_,hy,rfl⟩,_,hz,rfl⟩
  exact Finset.mem_sub.mpr ⟨_,h _ _ _ ha hc hg,_,h _ _ _ hb hd he,by abel⟩

lemma space_bound (hs : S.Nonempty)
    (hl : ((S+S).card:ℝ) ≤ exp (33000*b^40)*S.card) :
    ((space S).card:ℝ) ≤ exp (396000*b^40)*S.card := by
  have he := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hs S 6 6)
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] at he
  have hp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have ht := (div_le_iff₀ hp).mpr hl
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply (pow_le_pow_left₀ (by positivity) ht (6+6)).trans
  rw [← exp_nat_mul]
  exact exp_monotone (by norm_num; linarith)

end DA.Model
end FourTerm
