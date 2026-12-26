module

public import FourTermBound.DVDELift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {E' K' A' p' : Vec d} {S : Finset (Pt d)}

lemma chart_step (h : Whole 1 (p'-p)) (hM : Whole (q*D) M) (hN : Whole (q*D) (A'-A))
    (hd : Bounded ((E'+K'+A'-p')-(E+K+A-p)) (1/4))
    (he : Bounded (E'-E) r) (hf : Bounded (K'-K-M) r) (hr : r ≤ 1/4) :
    p' = p + (M+(A'-A)) := by
  have hw : Whole 1 (p'-p-(M+(A'-A))) :=
    fun i => (h i).sub (((hM.add hN) i).cast)
  have hz : p'-p-(M+(A'-A)) = 0 := by
    apply hw.bounded_zero (r:=3/4) _ (by norm_num)
    intro i
    have h₁ := abs_le.mp (hd i)
    have h₂ := abs_le.mp (he i)
    have h₃ := abs_le.mp (hf i)
    simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ h₃ ⊢
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hr]
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz)

lemma chart_pair (hg : LowLaw G b) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hs : ∀ j ∈ S, smallRow j (exp b)) (hi : ∀ x y, x ∈ Signal.nullspace S →
      y ∈ Signal.nullspace S → G.cross x y 0 = 0)
    (hk : K ∈ Signal.nullspace S) (hk' : K' ∈ Signal.nullspace S)
    (hM : Whole (q*D) M) (hN : Whole (q*D) (A'-A))
    (hA : HasDen D A) (hA' : HasDen D A') (hp : HasDen D p) (hw : Whole 1 (p'-p))
    (hE : Bounded E' a) (hu : Bounded ((E+K+A-p)-E) a)
    (hd : Bounded ((E'+K'+A'-p')-(E+K+A-p)) (1/4))
    (he : Bounded (E'-E) r) (hf : Bounded (K'-K-M) r) (hr' : r ≤ 1/4)
    (hh : d*(exp b*r) < 1) :
    ModSmall q (2*exp b*a*(2*r)) (adjust G E' K' A' p' - adjust G E K A p) := by
  let f := K'-K-M
  have hm : M+f ∈ Signal.nullspace S := by
    rw [show M+f = K'-K by unfold f; abel]
    exact (Signal.nullspace S).sub_mem hk' hk
  obtain ⟨hmi,hfi⟩ := hM.lift hs hm hf hh
  have hp' := chart_step hw hM hN hd he hf hr'
  have hfr : Bounded f (2*r) := fun i => (hf i).trans (by linarith only [hr])
  have hef : Bounded (E'-E+f) (2*r) := by
    intro i
    exact (abs_add_le _ _).trans ((add_le_add (he i) (hf i)).trans (by linarith))
  have h := chart_estimate hg (by positivity) ha (hi _ _ hk hmi) (hi _ _ hfi hk)
    (hi _ _ hfi hmi) hM hN hA (by rwa [add_sub_cancel]) hp (by rwa [add_sub_cancel]) hu hfr hef
  rw [add_sub_cancel,show K+M+f = K' by unfold f; abel,add_sub_cancel,← hp'] at h
  exact h

end DE
end FourTerm
