module

public import FourTermBound.DVDNBaseMean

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

def core (p : ℕ) (w : ℝ) (U : Fiber I d) (f : Pt I.n → ℝ) (i : Pt I.n) :=
  if Near U.centered i (inner (FourTerm.gap p) w) then f i else 0

def region (p : ℕ) (w : ℝ) (U : Fiber I d) (i : Pt I.n) : ℝ :=
  if Near U.centered i (outer (FourTerm.gap p) w) then 1 else 0

def share (p : ℕ) (w : ℝ) (U : Fiber I d) :=
  avg I.sites (region p w U)

lemma core_range (call : Call p C δ w t I f U) (i : Pt I.n) (hi : i ∈ I.sites) :
    0 ≤ core p w U f i ∧ core p w U f i ≤ 1 := by
  unfold core
  split
  · exact call.sparse.bounds i hi
  exact ⟨le_rfl,zero_le_one⟩

lemma region_range (p : ℕ) (w : ℝ) (U : Fiber I d) (i : Pt I.n) :
    0 ≤ region p w U i ∧ region p w U i ≤ 1 := by
  unfold region
  split <;> norm_num

lemma score_region (call : Call p C δ w t I f U) :
    t*share p w U < avg I.sites (core p w U f) := by
  rw [share,← sub_pos,← avg.mul,← avg.sub]
  apply (avg.pos_iff (card_pos.mp I.card_pos)).mpr
  apply lt_of_lt_of_eq call.score
  exact sum_congr rfl fun i _ => by simp [reward,core,region,mul_ite]

def buffer (p : ℕ) (w : ℝ) := FourTerm.gap p*w/2

lemma extend_near {x : Pt I.n} (h : Near U.centered x (inner (FourTerm.gap p) w))
    {y : Pt I.n} (he : bounds (value U.centered x) (value U.centered y) (buffer p w)) :
    Near U.centered y (outer (FourTerm.gap p) w) := by
  intro j
  obtain ⟨m,hm⟩ := h j
  obtain ⟨n,hn⟩ := he j
  simp only [value] at hn
  refine ⟨m-n,?_⟩
  rw [Int.cast_sub,show (U.centered j).eval y - (m-n:ℝ) =
    ((U.centered j).eval x - m) - ((U.centered j).eval x - (U.centered j).eval y - n) by ring]
  apply (abs_sub _ _).trans
  exact (add_le_add hm hn).trans (le_of_eq (by unfold inner buffer outer;ring))

lemma return_region {x : Pt I.n} (h : Near U.centered x (inner (FourTerm.gap p) w)) (y : Pt I.n) :
    returnSite U.centered x (buffer p w) y ≤ region p w U y := by
  unfold returnSite
  split
  next he => simp only [region,ite_eq_left (extend_near h he),le_refl]
  exact (region_range _ _ _ _).1

end DN
end FourTerm
