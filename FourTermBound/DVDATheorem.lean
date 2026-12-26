module

public import FourTermBound.DVDAVolumePrice
public import FourTermBound.DVDAPullRows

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

open ShiftRoth Price
variable {X : Finset (ZMod q)}

lemma Copy.dense [NeZero q] (hs : S.Nonempty) (hc : Copy q S f X)
    (hq : q = order S) (hb : 10^600 ≤ b)
    (hl : ((S+S).card:ℝ) ≤ exp (33000*b^40)*S.card) :
    2*exp (-(level b)) ≤ size X / size (univ : Finset (ZMod q)) := by
  rw [le_div_iff₀ (size_pos.mpr univ_nonempty)]
  apply group_price hb (size_nonneg _)
  rw [size,card_univ,ZMod.card,congrArg (Nat.cast (R:=ℝ)) hq,order,Nat.cast_mul,Nat.cast_ofNat]
  have ht : (S.card:ℝ) ≤ size X * 16 := by unfold size; exact_mod_cast hc.count
  exact mul_le_mul_of_nonneg_left ((space_bound hs hl).trans
    (mul_le_mul_of_nonneg_left ht (exp_pos _).le)) (by norm_num)

theorem integer_box {S : Finset (DG.Model.PairInt n)}
    (hb : 10^600 ≤ b) (hs : S.Nonempty)
    (hl : ((S+S).card:ℝ) ≤ exp (33000*b^40)*S.card) :
    DG.Model.Contains S b := by
  let : NeZero (order S) := ⟨(order_pos hs).ne'⟩
  obtain ⟨f,X,hx⟩ := copy (separated n) hs
  obtain ⟨Γ,w,hw,hr,ht,he⟩ := density (level_ok hb) (wide hb) (hx.dense hs rfl hb hl)
  obtain ⟨m,M,σ,hm,hp,hi,hu,hc⟩ := Lattice.cyclic hw
  have hh := rank_price hb (n:=Γ.card) hr
  have hy : (m:ℝ) ≤ ((Γ.card+1:ℕ):ℝ) := by exact_mod_cast hm
  have hs' : (S.card:ℝ) ≤ size (univ : Finset (ZMod (order S))) := by
    rw [size,card_univ,ZMod.card]
    exact_mod_cast order_ge hs
  exact get_box hx hi (fun x h => he _ (hu x h)) hp
    (hy.trans (hh.trans (pow_le_pow_right₀ (one hb) (by decide))))
    (total_price hb hh (hs'.trans ht.le_exp) hc)

theorem small_doubling {D : ℕ} (hd : 10^600 ≤ (D:ℝ)) : DG.Model.SmallDoubling D := by
  intro b _ hb n _ _ S hs hl
  exact integer_box (hd.trans hb) hs hl

end DA.Model
end FourTerm
