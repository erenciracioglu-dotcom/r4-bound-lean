module

public import FourTermBound.DVDIFamily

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

variable {α : Type} {Q : Rule α} {c : ℝ} {P : α → Prop} {f : α → Pt I.n → ℝ}

/-- One slice and one test, with the orbit still selected separately
for each qualifying path. This uses a finite weighted distribution,
including the possibility of discarding exceptional nodes. -/
theorem select (uni : Uniform C c) (hc : 0 < c) (hc' : c ≤ 1/4) (hd : δ ≤ c/4)
    (ht : 0 < t) (ht' : t ≤ 1) (hI : 0 < I.n) (hb : 100 ≤ b)
    (hn : (I.n:ℝ) ≤ b) (hl : I.Long (3*b)) (hw : size C I.n t ≤ b)
    (hm : exp (-(b^2)) ≤ Q.prob P) (hs : ∀ i ∈ Q.nodes, P i →
      Sparse I (f i) ∧ (1-δ)*t ≤ avg I.sites (f i)) :
    ∃ (A : Item) (V : Progressions I.n), A.allowed C b t ∧ Slice b I V ∧
      threshold b ≤ Q.prob (fun i => P i ∧ Hit b c t I (f i) A V) := by
  obtain ⟨L,hL,hA,h⟩ := list_hit uni hc hc' hd ht ht' hI hb hn hl hw
  let S := L ×ˢ choices b I
  let E := fun a : Item × Progressions I.n => fun i => P i ∧ Hit b c t I (f i) a.1 a.2
  have he : ∀ i ∈ Q.nodes, P i → ∃ a ∈ S, E a i := by
    intro i hi hp
    obtain ⟨hf,ha⟩ := hs i hi hp
    obtain ⟨A,h₁,V,h₂,h₃⟩ := h _ hf ha
    exact ⟨(A,V),mem_product.mpr ⟨h₁,h₂⟩,hp,h₃⟩
  have ha : (S.card:ℝ)*threshold b < Q.prob P := by
    unfold S
    rw [card_product,Nat.cast_mul]
    apply lt_of_le_of_lt _ ((count_loss hb).trans_le hm)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hL (choices_count hb hn) (by positivity)
      (exp_pos _).le) (exp_pos _).le
  obtain ⟨⟨A,V⟩,hv,hh⟩ := Rule.pigeonhole E he ha
  obtain ⟨h₁,h₂⟩ := mem_product.mp hv
  exact ⟨A,V,hA _ h₁,choices_all h₂,hh.le⟩

end DI
end FourTerm
