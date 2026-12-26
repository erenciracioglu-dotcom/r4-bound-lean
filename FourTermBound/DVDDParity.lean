module

public import FourTermBound.DVDDGrow
public import FourTermBound.DVDDHalve

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DD.Binary
variable {n k l : ℕ} {F : Pt n → ℝ → Prop} {D r : ℝ}
  {S : Finset (Pt n)} {Y : Fin k → Pt n} {ω : Fin k → ℝ}

def Halves (F : Pt n → ℝ → Prop) :=
  ∀ x s, F (x+x) s → F x (s/2)

def Discrete (F : Pt n → ℝ → Prop) (r : ℝ) :=
  ∀ x s, s < r → F x s → x = 0

def ProductBound (F : Pt n → ℝ → Prop) (S : Finset (Pt n)) (D : ℝ) :=
  ∃ (m : ℕ) (Y : Fin m → Pt n) (ω : Fin m → ℝ),
    Free F Y ω ∧ (S.card:ℝ) * (∏ i, ω i) ≤ (2*D)^m

lemma singleton_bound (hs : S.card ≤ 1) : ProductBound F S D := by
  refine ⟨0,Fin.elim0,Fin.elim0,⟨linearIndependent_empty_type,fun i => i.elim0,fun i => i.elim0⟩,?_⟩
  rw [prod_of_isEmpty,mul_one,pow_zero]
  exact_mod_cast hs

lemma step (hd : 0 < D) (hs : Diameter F S D) (hn : S.Nonempty)
    {U : Finset (Pt n)} (hc : S.card ≤ U.card * (S.image bits).card)
    (hi : ProductBound F U (D/2)) : ProductBound F S D := by
  obtain ⟨k,Y,ω,h,he⟩ := hi
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  obtain ⟨m,Z,w,hf,hg,hp⟩ := h.grow hd he (Nat.le_add_left n k)
  refine ⟨m,Z,w,hf,?_⟩
  have hb : (S.card:ℝ) ≤ (U.card:ℝ) * 2^m := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left _ (hg.count hs hn))
  have hw : 0 ≤ ∏ i, w i := prod_nonneg fun i _ => (hf.pos _).le
  apply (mul_le_mul_of_nonneg_right hb hw).trans
  rw [mul_pow,mul_comm (U.card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem recurse (hf : Halves F) (hr : Discrete F r) (hn : S.Nonempty)
    (hs : Diameter F S D) (hd : 0 < D) (he : D < 2^l * r) : ProductBound F S D := by
  induction l generalizing D S with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact singleton_bound (card_le_one.mpr fun x hx y hy =>
      sub_eq_zero.mp (hr _ _ he (hs x hx y hy)))
  | succ l ih =>
    obtain ⟨U,hu,hp,hb,hc⟩ := largest hn
    apply step hd hs hn hc
    apply ih (hp.image _) _ (by positivity)
    · rw [pow_succ] at he
      linarith only [he]
    intro a ha b hb'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    apply hf
    rw [twice (hb x hx y hy)]
    exact hs x (hu hx) y (hu hy)

theorem full (hf : Halves F) (hp : 0 < r) (hr : Discrete F r) (hn : S.Nonempty)
    (hs : Diameter F S 2) (ht : ∀ z : Bits n, ∃ x, F x 4 ∧ bits x = z) :
    ∃ (Y : Fin n → Pt n) (ω : Fin n → ℝ), Free F Y ω ∧
      (S.card:ℝ) * (∏ i, ω i) ≤ 4^n := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt ((2:ℝ)/r) (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,Y,ω,h,he⟩ := recurse hf hr hn hs (by norm_num) ((div_lt_iff₀ hp).mp hl)
  rw [show (2:ℝ)*2 = 4 by norm_num] at he
  obtain ⟨m,Z,w,hf',hc,hb⟩ := h.grow (by norm_num) he (Nat.le_add_left n k)
  obtain rfl := hf'.complete hc ht
  exact ⟨Z,w,hf',hb⟩

end DD.Binary
end FourTerm
