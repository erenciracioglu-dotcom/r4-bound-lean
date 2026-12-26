module

public import FourTermBound.DVPhaseBook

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

variable {t : ℕ} {B : ℝ} {S : DK.Frame t}
  {Φ : Finset (Vec n)} {R : Finset (Pt t)}


variable {θ : Pt J.n → Vec t} {ψ : Pt J.n → Pt n}

def Partners (R : Finset (Pt t)) (Φ : Finset (Vec n)) (L : ℝ)
    (J : Box) (θ : Pt J.n → Vec t) (ψ : Pt J.n → Pt n) :=
  ∀ u ∈ R, ∃ ξ ∈ Φ, Strong J L (fun x => rowValue u (θ x) + form 0 ξ (ψ x))

lemma Partners.choose_code {R' : Finset (Pt t)} (h : Partners R Φ L J θ ψ)
    (ht : R ⊆ R') (hb : Signal.Selection.Basis R S) :
    ∃ o ∈ book Φ R', o.frame = S ∧ Paired S J L θ (o.value ∘ ψ) := by
  have hf (i) : ∃ ξ, i ∉ S.free →
      ξ ∈ Φ ∧ Strong J L (fun x => rowValue (S.M i) (θ x) + form 0 ξ (ψ x)) := by
    by_cases hi : i ∈ S.free
    · exact ⟨0,fun hn => (hn hi).elim⟩
    obtain ⟨ξ,hξ,hv⟩ := h _ (hb.uses.2 i hi)
    exact ⟨ξ,fun _ => ⟨hξ,hv⟩⟩
  choose ξ hξ using hf
  refine ⟨Code.encode S ξ,recorded hb.uses ht (fun i hi => (hξ i hi).1),
    Code.correct hb.uses _,fun i hi => ?_⟩
  simp only [Function.comp_apply,Code.at_row hi]
  exact (hξ i hi).2

lemma count_letters (hL : 100 ≤ L) (hr : (R.card:ℝ) ≤ exp L)
    (hΦ : (Φ.card:ℝ) ≤ exp L) :
    ((letters Φ R).card:ℝ) ≤ exp (3*L) := by
  have ht : (letters Φ R).card ≤ R.card * Φ.card + 1 := by
    unfold letters
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (card_product _ _).le) 1)
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,show 3*L=L+L+L by ring,exp_add,exp_add]
  have he : 2 ≤ exp L := by linarith only [hL,add_one_le_exp L]
  have hm : 1 ≤ exp L * exp L := one_le_mul_of_one_le_of_one_le (by linarith only [he])
    (by linarith only [he])
  linarith only [mul_le_mul hr hΦ (Nat.cast_nonneg _) (exp_pos _).le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ exp L*exp L by positivity),hm]

lemma count_book (hL : 100 ≤ L) (hr : (R.card:ℝ) ≤ exp L)
    (hΦ : (Φ.card:ℝ) ≤ exp L) :
    ((book Φ R).card:ℝ) ≤ exp (t*(3*L)) := by
  simp only [book,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (count_letters hL hr hΦ) _

end Phase
end FourTerm
