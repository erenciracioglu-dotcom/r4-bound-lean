module

public import FourTermBound.DVDADoubling
public import FourTermBound.DVDAPairBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

variable {S T : Finset (PairInt I.n)} {p q : PairInt I.n}

open Matrix Progression
attribute [local instance 2100] classicalPad
attribute [local irreducible] npowRec
variable {D : ℕ} {V R : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ}
  {W : Padded I → ℝ}

lemma IntegerSet.strong (h : IntegerSet I f (b^40) A S) (hb : 100 ≤ b)
    (hi : (I.n:ℝ) ≤ b) (he : InFour S b V R M) :
    Strong I V M b := by
  refine ⟨hb,hi,he.rank,he.pos,?_,lift_cost hb h.many he.size⟩
  intro v hv w hw ha
  exact he.proper hv hw (h.proper (he.inside _ hv) (he.inside _ hw) ha)

theorem IntegerSet.found (h : IntegerSet I (fun x => W x) (b^40) A S) (hb : 100 ≤ b)
    (hi : (I.n:ℝ) ≤ b) (hw : ∀ x, |W x| ≤ 1) (hs : Contains S b) :
    Found I b W := by
  obtain ⟨d,V,R,M,he⟩ := hs
  apply (h.strong hb hi he).from_joint (R:=R) hw h.base
  intro v hv
  exact h.inside.diff (he.inside v (box_mono (by norm_num) hv))

theorem SmallDoubling.found (h : SmallDoubling D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < I.n) (hi : (I.n:ℝ) ≤ b) (hw : ∀ x, |W x| ≤ 1)
    (hc : exp (-(b^40)) ≤ (pairing I).cube (fun x => W x)) :
    Found I b W := by
  have hf (x) : ‖(W x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw x
  obtain ⟨A,S,hs⟩ := model hf (hb.trans (rank_base hb)) (hi.trans (rank_base hb)) hc
  exact hs.found hb hi hw (h b hb hd _ hn hi S hs.nonempty hs.sum)

end DG.Model
end FourTerm
