module

public import FourTermBound.DVLocalList

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

variable (D : Plan Z.V q M)
  (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) (hs : alignedScore R Z L hg G a₁)
  (he : 2*(A.total:ℝ)/M ≤ DI.threshold (B p)/8)
  (V : (Fin A.total → ℕ) → Segment A b) (c : (Fin A.total → ℕ) → Pt I.n → ℝ)
  (hp : ∀ x ∈ D.starts, (V x).V = D.piece x)
  (hj : ∀ x ∈ D.starts, ∀ z ∈ (V x).V.support,
    1 + signedAt R Z L hg G a₁ z ≤ c x (R.R.site z) + DI.threshold (B p)/8)

include ha hs he hp hj in
lemma subscore : successful R Z D.starts V c := by
  have hd : 0 ≤ DI.threshold (B p)/8 := div_nonneg (exp_pos _).le (by norm_num)
  have hh := D.sample hd (fun z => 1 + signedAt R Z L hg G a₁ z)
    (fun x z => c x (R.R.site z)) (sample_cap R Z L hg G a₁ ha)
    (fun x hx => by rw [← hp x hx]; exact hj x hx)
  rw [avg.add,avg.const Z.V.present] at hh
  refine le_trans ?_ (hh.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold alignedScore at hs
    linarith only [hs,he]
  apply sum_le_sum
  intro x hx
  rw [along,hp x hx]

variable (call : Call p C δ w t I f U)
  (hb : B p ≤ b) (hm : exp b ≤ (modulusLimit (budget p w):ℝ))
  (hc : exp (B p) * (M:ℝ)^4 ≤ exp b)
  (hn : localList R Z L hg G a₁ N q M)

include ha hs he call hb hm hc hn in
theorem prepare_local (hw : winning Z a₁ R) (hl : G.limited Z.intervals)
    (D : Plan Z.V q M) : Prepared b N Z a₁ R := by
  let V := pieceAt Z D call hb hm hc
  have hv : ∀ x ∈ D.starts, (V x).V = D.piece x :=
    fun x hx => known_piece Z D call hb hm hc hx
  have ht := enough_time call hm hc
  have he' := fun x hx => localList.entry (V x) ht hn hx (hv x hx)
  choose! g h₁ h₂ h₃ using he'
  exact ⟨hw,hg,L,G,hl,_,D.starts,V,g,make_packing Z D call hb hm hc,
    pieces_count Z D call hb hm hc,fun x hx => ⟨h₁ x hx,h₂ x hx⟩,
    subscore R Z L hg G a₁ D ha hs he V g hv h₃⟩

end Segment
end DN
end FourTerm
