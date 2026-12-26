module

public import FourTermBound.DVDesignated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}
open Matrix
variable {e : Moving j × Bool → Fin n}
variable {I : Box} {V : Progressions I.n}
namespace Layout
variable {a : ℕ} (D : Layout I j a L)

lemma either {α : Type} {s : Finset α} {P Q R : α → Prop}
    (h : ∀ x ∈ s, P x → Q x ∨ R x) : freq s P ≤ freq s Q + freq s R := by
  rw [freq,freq,freq,← avg.add]
  apply avg.mono
  intro x hx
  specialize h x hx
  by_cases hp : P x
  · rcases h hp with he|he <;> simp [hp,he] <;> split <;> norm_num
  simp only [hp,ite_false]
  split <;> split <;> norm_num

def thinAffine (hj : j ≤ 3) (b : ℝ) (X : Table I.n j) :=
  |((Cube.pivot (D.trial X) (minor hj)).det:ℝ)| < exp (-(b^4))*(L:ℝ)^j

def singularProducts (b : ℝ) (X : Table I.n j) :=
  ∃ z, |(scaled (D.pairs z) X L).det| < exp (-(b^4))

lemma products (hv : DI.Slice b I V) (hb : 100 ≤ b) (hj : j ≤ 3)
    (hL : exp (b^3) ≤ L) (ha : (a:ℝ) ≤ exp b) :
    freq (cubes j V) (D.singularProducts b) ≤ exp (-999*b) := by
  let R (z : Fin a) (X : Table I.n j) := |(scaled (D.pairs z) X L).det| < exp (-(b^4))
  apply (freq.union (u:=univ) R
    (fun _ _ h => by obtain ⟨z,hz⟩ := h; exact ⟨z,mem_univ _,hz⟩)).trans
  have h (z : Fin a) : freq (cubes j V) (R z) ≤ exp (-1000*b) :=
    product_small hv hb hj hL (D.pairs_inj z) (D.pairs_size z)
  apply (sum_le_sum fun z _ => h z).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans
  rw [← exp_add]
  ring_nf
  exact le_rfl

/-- DOcount §2 at the actual slice. This applies to all orders up
to three, including order zero, and all the real outputs at once. -/
theorem failure (hv : DI.Slice b I V) (hb : 100 ≤ b) (hj : j ≤ 3)
    (hL : exp (b^3) ≤ L) (ha : (a:ℝ) ≤ exp b) :
    freq (cubes j V) (fun X => ¬ D.Good hj b X) ≤ exp (-3*b) := by
  have h₁ : freq (cubes j V) (D.thinAffine hj b) ≤ exp (-1000*b) :=
    affine_small hv hb hj hL (D.kernel_inj.comp (show Function.Injective (minor hj) by
      intro i t h; exact Fin.ext (congrArg (@Fin.val 32) h))) (fun _ => D.kernel_size _)
  let A (X : Table I.n j) := Full (D.trial X) ∧ exp (b^4) < (index (D.trial X):ℝ)
  have h₂ : freq (cubes j V) A ≤ exp (-700*b) := slice_index hv hb hj D.kernel_inj D.kernel_size
  have h₃ := D.products hv hb hj hL ha
  have hall : freq (cubes j V) (fun X => A X ∨ D.singularProducts b X) ≤
      exp (-700*b) + exp (-999*b) :=
    (either (fun _ _ hh => hh)).trans (add_le_add h₂ h₃)
  apply le_trans (b:=exp (-1000*b) + (exp (-700*b) + exp (-999*b)))
  · apply le_trans _ (add_le_add h₁ hall)
    apply either
    intro X _ h
    by_cases hh : D.thinAffine hj b X
    · exact Or.inl hh
    right
    have hn := le_of_not_gt hh
    have hp := strong_full (X:=D.trial X) (p:=minor hj)
      (Nat.cast_pos.mp ((exp_pos _).trans_le hL)) hn
    by_cases he : exp (b^4) < (index (D.trial X):ℝ)
    · exact Or.inl ⟨hp,he⟩
    right
    by_contra hy
    exact h ⟨hn,hp,le_of_not_gt he,fun z => le_of_not_gt (fun hz => hy ⟨z,hz⟩)⟩
  have he : 3*exp (-700*b) ≤ exp (-3*b) := by
    apply (mul_le_mul_of_nonneg_right
      (show 3 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  linarith only [he,exp_monotone (show -1000*b ≤ -700*b by linarith only [hb]),
    exp_monotone (show -999*b ≤ -700*b by linarith only [hb])]

end Layout
end Count
end Cubes
end FourTerm
