module

public import FourTermBound.DVDAFourLift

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

variable {a c e : ZMod q} {X : Finset (ZMod q)}

lemma Match.unique (h : Match q S f a x) (h' : Match q S f c x) : a = c := by
  obtain ⟨i,hi,he⟩ := h.error
  obtain ⟨j,hj,he'⟩ := h'.error
  have ht : |((i-j:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp he']
  have hz : i = j := sub_eq_zero.mp (by
    have hh : |i-j| < (1:ℤ) := by exact_mod_cast ht
    have hm := abs_lt.mp hh
    omega)
  rw [← hi,← hj,hz]

lemma Match.add (hf : Safe q (space S) f) (hx : Match q S f a x) (hy : Match q S f c y)
    (hz : Match q S f (a+c) z) : x+y = z := by
  obtain ⟨i,hi,he⟩ := hx.error
  obtain ⟨j,hj,he'⟩ := hy.error
  obtain ⟨k,hk,he''⟩ := hz.error
  apply sub_eq_zero.mp
  apply hf.force (j:=i+j-k) (relation_in hx.mem hy.mem hz.mem)
  · rw [Int.cast_sub,Int.cast_add,hi,hj,hk,sub_self]
  rw [map_sub,map_add,Int.cast_sub,Int.cast_add,abs_lt]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp he',abs_le.mp he'']

structure Copy (q : ℕ) (S : Finset G) (f : G →+ ℝ) (X : Finset (ZMod q)) : Prop where
  safe : Safe q (space S) f
  count : S.card ≤ X.card*16
  back : ∀ a, Four X a → ∃ x, Match q S f a x

theorem copy (h : Separates G) (hs : S.Nonempty) :
    ∃ f X, Copy (order S) S f X := by
  obtain ⟨f,hf⟩ := choose_safe h (q:=order S) rfl (space_ne hs)
  obtain ⟨U,hu,hb,hn⟩ := batch f hs
  refine ⟨f,U.image (shadow (order S) f),hf,?_,fun _ ha => pull_four hu hb ha⟩
  rw [card_image_iff.mpr (shadow_inj hf hu hb)]
  exact hn

end DA.Model
end FourTerm
