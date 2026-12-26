module

public import FourTermBound.DVDEMean
public import FourTermBound.DVDEFiberMass
public import FourTermBound.DVDETree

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

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

open DH Control DJ
variable {F : Test d k} {g : Orbit I.n d k} {j : Pt k} {T : Vec d → ℂ}
  {S : DK.Frame k} {U : Forms I.n}

variable {e : ℕ}

variable {ask : ℕ → ℕ → Prop} {f : Pt I.n → ℝ}


lemma core (h : Setting I b) (hp : Matches D p o) (hs : 0 < D*q)
    (hh : ((D*q:ℕ):ℝ) ≤ exp (b^34)) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    ∃ V, Child I D o q V ∧ |avg V.support f - avg (fiber I (D*q) p) f| ≤ exp (-(b^4)) := by
  obtain ⟨V,hv,ha⟩ := h.child hs hh hp
  refine ⟨V,hv,?_⟩
  rw [← hv.step]
  rw [← hv.step] at hh
  exact drop_abs V.present (hv.contains ha) (mass h hv hh ha) fun z _ => hf z

lemma present (h : Setting I b) (hd : 0 < D) (hh : (D:ℝ) ≤ exp (b^34)) (o : Pt I.n) :
    (fiber I D o).Nonempty := by
  obtain ⟨V,hv,ha⟩ := h.child (D:=D) (q:=1) (by simpa using hd)
    (by simpa using hh) (Matches.same D o)
  simpa only [hv.step,mul_one] using V.present.mono (hv.contains ha)

lemma Flat.pair (hh : Flat I b ask f D o) (h : Setting I b) (hq : Allowed b ask D q)
    (hd : 0 < D) (hs : ((D*q:ℕ):ℝ) ≤ exp (b^34)) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hp : Matches D p o) (hp' : Matches D x₀ o) :
    |avg (fiber I (D*q) p) f - avg (fiber I (D*q) x₀) f| ≤ 12*exp (-(b^4)) := by
  obtain ⟨V,hv,ha⟩ := core h hp (Nat.mul_pos hd hq.1) hs hf
  obtain ⟨W,hw,hb⟩ := core h hp' (Nat.mul_pos hd hq.1) hs hf
  have he := hh q hq V W hv hw
  rw [gap,cavg.cast,cavg.cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  rw [abs_le] at ha hb ⊢
  rw [abs_lt] at he
  constructor <;> linarith only [ha,hb,he]

lemma Flat.full (hh : Flat I b ask f D o) (h : Setting I b) (hq : Allowed b ask D q)
    (hd : 0 < D) (hs : ((D*q:ℕ):ℝ) ≤ exp (b^34)) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hp : Matches D p o) :
    |avg (fiber I (D*q) p) f - avg (fiber I D o) f| ≤ 12*exp (-(b^4)) := by
  have ha : (D:ℝ) ≤ exp (b^34) :=
    le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right D hq.1)) hs
  rw [abs_sub_comm]
  apply all_classes (rems (D*q)) (present h hd ha o)
  intro z hz
  have hz' := (mem_fiber.mp hz).2
  rw [refine_fiber (q:=q) hz']
  exact hh.pair h hq hd hs hf hz' hp

end Branch

end DE
end FourTerm
