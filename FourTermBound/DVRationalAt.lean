module

public import FourTermBound.DVRowFractions
public import FourTermBound.DVCorrectionChange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}


open Smoothing
variable {u v : Pt n → Vec d} {C : ℝ}

def RationalAt (L : ℝ) (u : Pt n → Vec d) :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp L ∧ Fractions q u

structure LowMap (L : ℝ) (T : Vec d →ₗ[ℝ] Vec f) : Prop where
  size : ∀ u : Vec d, ∀ t : ℝ, 0 ≤ t → Bounded u t → Bounded (T u) (exp L * t)
  multiples : ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp L ∧
    ∀ p : Pt d, ∃ z : Pt f, (q:ℝ) • T (asReal p) = asReal z

lemma RationalAt.raise (h : RationalAt L u) (hl : L ≤ B) : RationalAt B u := by
  obtain ⟨q,hq,he,hr⟩ := h
  exact ⟨q,hq,he.trans (exp_monotone hl),hr⟩

lemma RationalAt.neg (h : RationalAt L u) : RationalAt L (fun y => -u y) := by
  obtain ⟨q,hq,he,hr⟩ := h
  exact ⟨q,hq,he,hr.neg⟩

lemma denom_prod (hp : (p:ℝ) ≤ exp L) (hq : (q:ℝ) ≤ exp B) :
    ((p*q:ℕ):ℝ) ≤ exp (L+B) := by
  rw [Nat.cast_mul,exp_add]
  exact mul_le_mul hp hq (by positivity) (exp_pos _).le

lemma RationalAt.add (h : RationalAt L u) (h' : RationalAt B v) :
    RationalAt (L+B) (fun y => u y + v y) := by
  obtain ⟨p,hp,he,hr⟩ := h
  obtain ⟨q,hq,hd,hs⟩ := h'
  exact ⟨p*q,Nat.mul_pos hp hq,denom_prod he hd,hr.plus hs hp hq⟩

lemma RationalAt.sub (h : RationalAt L u) (h' : RationalAt B v) :
    RationalAt (L+B) (fun y => u y - v y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma RationalAt.cross (h : RationalAt L u) (h' : RationalAt B v) (G : Law d k) :
    RationalAt (L+B) (fun y => G.cross (u y) (v y)) := by
  obtain ⟨p,hp,he,hr⟩ := h
  obtain ⟨q,hq,hd,hs⟩ := h'
  exact ⟨p*q,Nat.mul_pos hp hq,denom_prod he hd,hr.cross hs⟩

lemma RationalAt.together {v : Pt n → Vec f} (h : RationalAt L u) (h' : RationalAt B v) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (L+B) ∧ Fractions q u ∧ Fractions q v := by
  obtain ⟨p,hp,he,hr⟩ := h
  obtain ⟨q,hq,hd,hs⟩ := h'
  exact ⟨p*q,Nat.mul_pos hp hq,denom_prod he hd,
    by rw [Nat.mul_comm]; exact hr.extend hq hp,hs.extend hp hq⟩

end DH
end FourTerm
