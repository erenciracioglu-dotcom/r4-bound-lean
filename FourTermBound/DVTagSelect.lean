module

public import FourTermBound.DVPhaseBins

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {I : Box} {r w : ℝ} {α : Type} {S : Finset α}

lemma tag_cost (hw : 100 ≤ w) (hr : 100*r ≤ w) (hn : (n:ℝ) ≤ w) :
    2*tiny w + n*(8*(2*tiny w)*exp (10*r)) ≤ exp (-(10*w)) := by
  have hn' : (n:ℝ) ≤ exp w := by linarith only [hn,add_one_le_exp w]
  have he : 2 ≤ exp w := by linarith only [hw,add_one_le_exp w]
  have he' : 8 ≤ exp w := by linarith only [hw,add_one_le_exp w]
  unfold tiny
  apply le_trans (b:=exp w*exp (-(20*w)) +
    exp w*(exp w*(exp w*exp (-(20*w)))*exp (10*r))) (by gcongr)
  simp only [← exp_add]
  apply le_trans (b:=exp (-(11*w)) + exp (-(11*w)))
  · apply add_le_add <;> exact exp_monotone (by linarith only [hw,hr])
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only

def together (I : Box) (w : ℝ) (f : α → Pt I.n → ℝ) (W : Finset α) :=
  ∀ s ∈ W, ∀ t ∈ W, ∀ x : Pt I.n, twice I x → |residual (f s x - f t x)| ≤ exp (-(10*w))

theorem tag_select {f : α → Pt I.n → ℝ} {v : Vec I.n}
    (hw : 100 ≤ w) (hr : 100*r ≤ w) (hn : (I.n:ℝ) ≤ w)
    (hs : S.Nonempty) (hf : ∀ s, Affine (f s))
    (hl : ∀ s ∈ S, load I (v-Pack.slope (f s)) ≤ exp (10*r)) :
    ∃ W ⊆ S, W.Nonempty ∧ (S.card:ℝ) ≤ exp (((I.n:ℝ)+1)*(21*w))*W.card ∧
      together I w f W := by
  obtain ⟨a,_,W,hW,hne,hc,he⟩ := bucket hs (fun s => tag I v r (f s))
    (show 0 < tiny w from exp_pos _) (fun t ht => tag_unit (hl t ht))
  refine ⟨W,hW,hne,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr hc)
    rw [Nat.cast_mul,← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (bucket_cost hw rfl) (Nat.cast_nonneg _)
  · intro s hs t ht x hx
    apply le_trans _ (tag_cost hw hr hn)
    apply tag_difference (hf s) (hf t) x hx (v:=v)
    intro i
    have h₁ := abs_le.mp (he s hs i)
    have h₂ := abs_le.mp (he t ht i)
    simp only [Pi.sub_apply] at h₁ h₂ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]

theorem all_tags {f : Fin k → α → Pt I.n → ℝ} {v : Fin k → Vec I.n}
    (hw : 100 ≤ w) (hr : 100*r ≤ w) (hn : (I.n:ℝ) ≤ w)
    (hs : S.Nonempty) (hf : ∀ j s, Affine (f j s))
    (hl : ∀ j, ∀ s ∈ S, load I (v j-Pack.slope (f j s)) ≤ exp (10*r)) :
    ∃ W ⊆ S, W.Nonempty ∧ (S.card:ℝ) ≤ exp (k*(((I.n:ℝ)+1)*(21*w)))*W.card ∧
      ∀ j, together I w (f j) W := by
  let good := fun j => together I w (f j)
  have keep : ∀ i V W, V ⊆ W → good i W → good i V :=
    fun _ _ _ h g s hs t ht => g s (h hs) t (h ht)
  have find (j : Fin k) (V : Finset α) (hv : V ⊆ S) (hne : V.Nonempty) :=
    tag_select hw hr hn hne (hf j) (fun s h => hl j s (hv h))
  obtain ⟨W,hW,hne,hc,hg⟩ := thin univ hs good keep find
  rw [card_univ,Fintype.card_fin] at hc
  exact ⟨W,hW,hne,hc,fun j => hg j (mem_univ _)⟩

end DJ
end FourTerm
