module

public import FourTermBound.DVSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing

namespace DT
variable {s h n a l j d g : ℕ} {x t : ℝ} {R : Blocks n a l} {V : Progressions n}
    {N : Vec a} {L : Blocks s h l} {J : Progressions s} {M : Vec h}

abbrev Gate (j d s n : ℕ) := Pt j → Pt d → Pt s → Pt n → Prop

def gated (m : ℕ) (β : Pt j → Pt d) (gate : Gate j d s n)
    (f : Pt j → Pt s → Pt n → ℝ) (i : Pt j) (u : Pt s) (v : Pt n) : ℝ :=
  if gate (rems m i) (rems m (β i)) (rems m u) (rems m v) then f i u v else 0

def mean (Y : Finset (Pt j)) (J : Progressions s) (V : Progressions n)
    (f : Pt j → Pt s → Pt n → ℝ) :=
  avg Y fun i => avg J.support fun u => avg V.support (f i u)

lemma outer_v (Y : Finset (Pt j)) (J : Progressions s) (V : Progressions n)
    (f : Pt j → Pt s → Pt n → ℝ) :
    mean Y J V f = avg V.support fun v => avg Y fun i => avg J.support fun u => f i u v := by
  unfold mean
  rw [avg.commute V.support]
  exact avg.congr fun _ _ => avg.commute _ _ _

lemma outer_u (Y : Finset (Pt j)) (J : Progressions s) (V : Progressions n)
    (f : Pt j → Pt s → Pt n → ℝ) :
    mean Y J V f = avg J.support fun u => avg Y fun i => avg V.support (f i u) :=
  avg.commute _ _ _

/-- Restrict both lists of inputs. Their relative probabilities sum to one. -/
lemma split_inputs (hR : Slice x t R V N) (hL : Slice x t L J M)
    (hj : J.step = V.step) (hg : 0 < g) (hb : (↑(V.step*g):ℝ) ≤ exp (x^250))
    {Y : Finset (Pt j)} {f : Pt j → Pt s → Pt n → ℝ} {b : ℝ} (hf : b < mean Y J V f) :
    ∃ (J' : Progressions s) (V' : Progressions n) (z : Pt s) (w : Pt n),
      Actual x t L J' M ∧ Actual x t R V' N ∧
      (∀ u ∈ J'.support, rems (V.step*g) u = z) ∧
      (∀ v ∈ V'.support, rems (V.step*g) v = w) ∧ b < mean Y J' V' f := by
  rw [outer_v] at hf
  obtain ⟨V',w,hV,hw,hv⟩ := choose_slice hR hg hb hf
  rw [← outer_v,outer_u] at hv
  obtain ⟨J',z,hJ,hz,hu⟩ := choose_slice hL hg (by rwa [hj]) hv
  rw [hj] at hz
  exact ⟨J',V',z,w,hJ,hV,hz,hw,by rwa [outer_u]⟩

lemma fixed_inputs (m : ℕ) (β : Pt j → Pt d) (gate : Gate j d s n)
    (f : Pt j → Pt s → Pt n → ℝ) {z : Pt s} {w : Pt n}
    (hu : ∀ u ∈ J.support, rems m u = z) (hv : ∀ v ∈ V.support, rems m v = w)
    (i : Pt j) :
    avg J.support (fun u => avg V.support (gated m β gate f i u)) =
      if gate (rems m i) (rems m (β i)) z w then
        avg J.support (fun u => avg V.support (f i u)) else 0 := by
  by_cases h : gate (rems m i) (rems m (β i)) z w
  · rw [ite_eq_left h]
    apply avg.congr
    intro u ha
    apply avg.congr
    intro v hb
    rw [gated,hu _ ha,hv _ hb,ite_eq_left h]
  · rw [ite_eq_right h]
    refine (avg.congr (g:=fun _ => 0) ?_).trans (avg.const J.present _)
    intro u ha
    refine (avg.congr (g:=fun _ => 0) ?_).trans (avg.const V.present _)
    intro v hb
    rw [gated,hu _ ha,hv _ hb,ite_eq_right h]

lemma split_sites {m : ℕ} (hm : 0 < m) (Y : Finset (Pt j)) (β : Pt j → Pt d)
    (f : Pt j → ℝ) (gate : Pt j → Pt d → Prop)
    {b : ℝ} (hb : 0 < b)
    (hf : (m:ℝ)^(j+d)*b <
      avg Y (fun i => if gate (rems m i) (rems m (β i)) then f i else 0)) :
    ∃ (r : Pt j) (t : Pt d),
      b < avg Y (fun i => if Matches m i r ∧ Matches m (β i) t then f i else 0) := by
  let key (i : Pt j) := (rems m i,rems m (β i))
  have he : ((Y.image key).card:ℝ) ≤ (m:ℝ)^(j+d) := by
    exact_mod_cast two_keys hm Y (fun x => x) β
  obtain ⟨a,ha,h⟩ := avg.restrict_select key ((mul_le_mul_of_nonneg_right he hb.le).trans_lt hf)
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  have hc : gate (rems m x) (rems m (β x)) := by
    by_contra hd
    apply (not_le_of_gt (hb.trans h))
    apply (avg.mono (g:=fun _ => 0) ?_).trans
    · simp [avg]
    intro i _
    split
    · next hi =>
        have h₁ := congrArg Prod.fst hi
        have h₂ := congrArg Prod.snd hi
        simp only [key] at h₁ h₂
        rw [h₁,h₂,ite_eq_right hd]
    · exact le_rfl
  refine ⟨x,β x,h.trans_eq (avg.congr ?_)⟩
  intro i _
  simp only [key,Prod.mk.injEq,matches_iff]
  split
  · next h₁ => rw [h₁.1,h₁.2,ite_eq_left hc]
  · rfl

end DT
end FourTerm
