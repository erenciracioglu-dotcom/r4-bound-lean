module

public import FourTermBound.DVDIUniform
public import FourTermBound.DVEvents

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

def threshold (b : ℝ) := exp (-(b^5))

lemma score_loss (hb : 100 ≤ b) : threshold b ≤ exp (-(b/100))/2 := by
  rw [threshold,le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hb,le_self_pow₀ (show 1 ≤ b by linarith only [hb]) (by decide : (5:ℕ) ≠ 0)]

lemma count_loss (hb : 100 ≤ b) :
    exp b * exp (b^3) * threshold b < exp (-(b^2)) := by
  rw [threshold,← exp_add,← exp_add,exp_lt_exp]
  have hu : 1 ≤ b := by linarith only [hb]
  linarith only [power_step hb (by decide : 3 < 5),hb,
    le_self_pow₀ hu (by decide : (3:ℕ) ≠ 0),pow_le_pow_right₀ hu (by decide : 2 ≤ 3)]

def Hit (b c t : ℝ) (I : Box) (g : Pt I.n → ℝ) (A : Item) (V : Progressions I.n) :=
  A.hit V (fun z => g z-(1+c)*t) (threshold b)

lemma qualify (hc : 0 < c) (hc' : c ≤ 1/4) (hd : δ ≤ c/4)
    (ht : 0 < t) {z : ℝ} (hz : (1-δ)*t ≤ z) :
    t/2 ≤ z ∧ 0 ≤ (1+2*c)*z ∧ (1+c)*t ≤ (1+2*c)*z := by
  have ha : t/2 ≤ z := by
    have hv : δ ≤ 1/2 := by linarith only [hd,hc']
    linarith only [hz,mul_le_mul_of_nonneg_right hv ht.le]
  have hu : 0 ≤ z := by linarith only [ha,ht]
  exact ⟨ha,by positivity,gain hc hc' hd ht hz⟩

lemma list_hit (uni : Uniform C c) (hc : 0 < c) (hc' : c ≤ 1/4) (hd : δ ≤ c/4)
    (ht : 0 < t) (ht' : t ≤ 1) (hI : 0 < I.n) (hb : 100 ≤ b)
    (hn : (I.n:ℝ) ≤ b) (hl : I.Long (3*b)) (hw : size C I.n t ≤ b) :
    ∃ L : Finset Item, (L.card:ℝ) ≤ exp b ∧ (∀ A ∈ L, A.allowed C b t) ∧
      ∀ g : Pt I.n → ℝ, Sparse I g → (1-δ)*t ≤ avg I.sites g →
        ∃ A ∈ L, ∃ V ∈ choices b I, Hit b c t I g A V := by
  obtain ⟨L,hL,hA,h⟩ := uni I b t hI hb ht ht' hw hl
  refine ⟨L,hL,hA,?_⟩
  intro g hg ha
  obtain ⟨he,hp,hq⟩ := qualify hc hc' hd ht ha
  obtain ⟨A,hA,V,hV,hg'⟩ := h g hg he
  let R : Candidate b I := ⟨V,hV,hb,hl⟩
  obtain ⟨G,hG⟩ := Item.reduce R hn hg hp hq hg'
  exact ⟨A,hA,R.inner,R.mem,G,(score_loss hb).trans hG⟩

end DI
end FourTerm
