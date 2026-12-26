module

public import FourTermBound.DVDNInjectivity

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

def mean (f : Pt I.n → ℝ) (L : Drawn A) :=
  avg A.box.sites (f ∘ L.R.site)

lemma mean_bounds (hf : Sparse I f) (L : Drawn A) :
    0 ≤ mean f L ∧ mean f L ≤ 1 :=
  ⟨avg.nonneg fun _ hx => (hf.bounds _ (L.R.into hx)).1,
    avg.bound (card_pos.mp A.box.card_pos) fun _ hx => (hf.bounds _ (L.R.into hx)).2⟩

variable {Q : Rule (Drawn A)}

lemma tail_mean {b : ℝ} (hf : Sparse I f) (hb : 0 ≤ b) :
    Q.apply (mean f) ≤ b + Q.prob (fun L => b ≤ mean f L) := by
  have hv := Q.cap hb (f:=fun _ => b) (fun _ _ => le_rfl)
  apply le_trans _ (add_le_add hv le_rfl)
  rw [Rule.prob,← Q.add]
  apply Q.mono
  intro L _
  split
  · exact (mean_bounds hf L).2.trans (le_add_of_nonneg_left hb)
  · next h => exact (lt_of_not_ge h).le.trans (le_add_of_nonneg_right le_rfl)

theorem productive_fraction (call : Call p C δ w t I f U) (hδ : 0 < δ) (ht : δ ≤ 1/2)
    (hd : Dominated call Q) (hm : (1-δ/4)*t ≤ Q.apply (mean f)) :
    δ*t/2 ≤ Q.prob (productive A.parameters (fun L => L.R.site) δ t f) := by
  let V : Drawn A → Prop := fun L => (1-δ)*t ≤ mean f L
  let E : Drawn A → Prop := fun L => ¬ A.injective L.R.inputs
  have he : Q.prob E ≤ δ*t/8 := (tilted_failure call hd).trans (allowance call)
  have hh : (1-δ/4)*t ≤ (1-δ)*t + Q.prob V :=
    hm.trans (tail_mean call.sparse (mul_nonneg (by linarith only [ht]) call.target.le))
  have hl : δ*t/2 ≤ Q.prob V - Q.prob E := by
    linarith only [he,hh,mul_pos hδ call.target]
  apply (hl.trans (Q.discard V E)).trans
  apply Rule.prob_mono
  intro L _ hL
  exact ⟨⟨L.R.cut (not_not.mp hL.2),rfl⟩,hL.1⟩

end DN
end FourTerm
