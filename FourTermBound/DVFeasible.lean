module

public import FourTermBound.DVDescent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

def returnSite {n d : ℕ} (A : Fin d → Quad n) (x : Pt n) (r : ℝ) (y : Pt n) : ℝ :=
  if bounds (value A x) (value A y) r then 1 else 0

/-- The lower mass estimate DK (1). -/
def Feasible (C : ℕ) : Prop :=
  ∀ (B : ℝ) (I : Box) (d : ℕ) (A : Fin d → Quad I.n) (x : Pt I.n) (r : ℝ),
    (C:ℝ) ≤ B → (I.n:ℝ) ≤ B → (d:ℝ) ≤ B → I.Long (B^12) →
    x ∈ I.sites → exp (-B) ≤ r → r ≤ 1/4 →
    exp (-(B^11)) ≤ avg I.sites (returnSite A x r)

namespace DK
variable {I : Box} {d : ℕ} {C : ℕ} {B k γ δ w g : ℝ} {A : Fin d → Quad I.n}
    {f : Pt I.n → ℝ}

lemma at_inner {t : ℝ} (h : Score I f A w t g) (hg : 0 ≤ g) :
    ∃ x ∈ I.sites, Near A x w := by
  obtain ⟨x,hx,he⟩ := sum_pos_select h
  refine ⟨x,hx,?_⟩
  by_contra hh
  rw [reward,ite_eq_right hh] at he
  split at he <;> linarith only [he,hg]

lemma discount_site {x : Pt I.n} (h : Near A x w) (hg : 0 ≤ g) (hδ : 0 ≤ δ) (y : Pt I.n) :
    reward f A w ((1+γ)*w) g y + δ*g*returnSite A x (γ*w) y ≤
    reward f A w ((1+γ)*w) ((1-δ)*g) y := by
  unfold returnSite
  split
  next he =>
    have hn : Near A y ((1+γ)*w) := by
      intro i
      obtain ⟨m,hm⟩ := h i
      obtain ⟨n,hn⟩ := he i
      simp only [value] at hn
      refine ⟨m-n,?_⟩
      rw [Int.cast_sub,show (A i).eval y - (m-n:ℝ) = ((A i).eval x - m) -
        ((A i).eval x - (A i).eval y - n) by ring]
      exact (abs_sub _ _).trans ((add_le_add hm hn).trans (le_of_eq (by ring)))
    simp only [reward,ite_eq_left hn]
    linarith only
  next =>
    simp only [reward,mul_zero,add_zero]
    split_ifs <;> linarith only [mul_nonneg hδ hg]

lemma many_returns (hc : 100 ≤ C) (h : DKInput C B k γ δ w g I f A)
    (ht : Feasible C) (x : Pt I.n) (hx : x ∈ I.sites) :
    exp (-((3*B)^11)) ≤ avg I.sites (returnSite A x (γ*w)) := by
  have hb : 100 ≤ B := (show (100:ℝ) ≤ C by exact_mod_cast hc).trans h.threshold
  have hn := h.count
  rw [Nat.cast_add] at hn
  have hl : 3*B ≤ B^2 := by nlinarith only [hb]
  have hp : 1 ≤ B := by linarith only [hb]
  have hk : 1 ≤ k := (one_le_pow₀ hp).trans h.cost
  have hq : (3*B)^12 ≤ k := by
    apply (pow_le_pow_left₀ (by positivity) hl _).trans
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hp (by decide)).trans h.cost
  refine ht _ _ _ _ _ _ (by linarith only [h.threshold,hb])
    (by linarith only [hb,hn,Nat.cast_nonneg (α:=ℝ) d])
    (by linarith only [hb,hn,Nat.cast_nonneg (α:=ℝ) I.n])
    (fun i => hq.trans ((le_self_pow₀ hk (by decide : (10:ℕ) ≠ 0)).trans (h.long i))) hx ?_ ?_
  · apply le_trans _ (mul_le_mul h.gapLo h.width (exp_pos _).le ((exp_pos _).le.trans h.gapLo))
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  · apply le_trans (mul_le_mul h.gapHi h.narrow ((exp_pos _).le.trans h.width) (by norm_num))
    norm_num

lemma slack (hb : 100 ≤ B) (hk : B^30 ≤ k) (hd : (d:ℝ) ≤ B)
    (hδ : exp (-B) ≤ δ) (hg : exp (-B) ≤ g) :
    margin k d < δ*g*exp (-((3*B)^11)) := by
  have hp : 1 ≤ B := by linarith only [hb]
  have hl : (3*B)^11 ≤ B^22 := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (show 3*B ≤ B^2 by nlinarith only [hb]) _)
    rw [← pow_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (d:ℝ)+1 ≤ exp B by linarith only [hd,add_one_le_exp B]) (exp_pos (-k)).le)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hδ hg (exp_pos _).le ((exp_pos _).le.trans hδ)) (exp_pos _).le)
  rw [← exp_add,← exp_add,← exp_add,exp_lt_exp]
  linarith only [hl,hk,hb,power_step hb (by decide : 22 < 30),
    le_self_pow₀ hp (by decide : (22:ℕ) ≠ 0)]

theorem discount (hc : 100 ≤ C) (h : DKInput C B k γ δ w g I f A) (ht : Feasible C) :
    margin k d < avg I.sites (reward f A w ((1+γ)*w) ((1-δ)*g)) := by
  have hb : 100 ≤ B := (show (100:ℝ) ≤ C by exact_mod_cast hc).trans h.threshold
  have hg := (exp_pos _).le.trans h.targetLo
  have hδ := (exp_pos _).le.trans h.discLo
  obtain ⟨x,hx,he⟩ := at_inner h.positive hg
  have hs := avg.mono (s:=I.sites) (fun y _ => discount_site (f:=f) (γ:=γ) he hg hδ y)
  rw [avg.add,avg.mul] at hs
  have hn := h.count
  rw [Nat.cast_add] at hn
  have h₀ := (avg.pos_iff I.present).mpr h.positive
  have h₁ := slack hb h.cost (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) I.n] : (d:ℝ) ≤ B)
    h.discLo h.targetLo
  have h₂ := mul_le_mul_of_nonneg_left (many_returns hc h ht x hx) (mul_nonneg hδ hg)
  linarith only [h₀,h₁,h₂,hs]

end DK
end FourTerm
