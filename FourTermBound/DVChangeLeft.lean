module

public import FourTermBound.DVInsertion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {R : ℝ}

lemma start_zero (G : Law d k) (y : Pair d k) : G.prod 0 y = y := by
  simp only [Law.prod,Prod.fst_zero,Prod.snd_zero,zero_add]
  have ht : G.cross 0 y.1 = 0 := by rw [cross_reverse,G.cross_zero,neg_zero]
  rw [ht,add_zero]

lemma bound_cross (hf : Data F b) {u w : Vec d} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hu : Bounded u r) (hw : Bounded w R) :
    Bounded (F.G.cross u w) (b^2 * exp b * R * r) := by
  have hv := hf.cross_pair (u:=u) (v:=0) hr hR (by simpa only [sub_zero] using hu) hw
  rwa [cross_reverse F.G 0,F.G.cross_zero,neg_zero,sub_zero] at hv

def conjugateCost (b R : ℝ) := 1+2*(b^2*exp b*R)

lemma conjugate_cap (hf : Data F b) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hx : Bounded x.1 R) (hy : Bounded y.1 r) (hz : Bounded y.2 r) :
    Bounded (conjugate F.G x y).1 (conjugateCost b R * r) ∧
    Bounded (conjugate F.G x y).2 (conjugateCost b R * r) := by
  unfold conjugateCost
  refine ⟨fun i => (hy i).trans (le_mul_of_one_le_left hr
    (le_add_of_nonneg_right (by positivity))),fun i => ?_⟩
  have he := abs_le.mp (bound_cross hf hr hR hy hx i)
  have ht := abs_le.mp (hz i)
  simp only [conjugate,cross_reverse F.G x.1,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,abs_le]
  constructor <;> linarith only [he,ht]

lemma change_at_left (hf : Data F b) (hr : 0 ≤ r)
    (hx : Bounded x.1 r) (hz : Bounded x.2 r) (g : Pair d k) :
    |F.read (F.G.prod x g) - F.read g| ≤ leftPrice b 0 * r := by
  rw [abs_sub_comm]
  have he := hf.left 0 x g le_rfl (by simp [Bounded]) hr
    (fun i => by simpa using hx i) (fun i => by simpa using hz i)
  rwa [start_zero] at he

end Signal
end FourTerm
