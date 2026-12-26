module

public import FourTermBound.DVReturnStep
public import FourTermBound.DVFeasible

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid Fourier
variable {d C : ℕ} {x y : Vec d} {B r s t : ℝ}

lemma test_nonneg (x : Vec d) (r : ℝ) : 0 ≤ testZero x r := by
  unfold testZero
  split <;> norm_num

lemma test_move (hc : bounds y x t) (hr : r+t ≤ s) : testZero x r ≤ testZero y s := by
  by_cases h : closeZero x r
  · have h' : closeZero y s := by
      intro i
      obtain ⟨a,ha⟩ := h i
      obtain ⟨b,hb⟩ := hc i
      refine ⟨a+b,?_⟩
      rw [Int.cast_add,show y i-(a+b:ℝ) = (x i-a)+(y i-x i-b) by ring]
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans hr)
    simp only [testZero,ite_eq_left h,ite_eq_left h',le_refl]
  · rw [testZero,ite_eq_right h]
    exact test_nonneg _ _

lemma next_radius (B : ℝ) (d : ℕ) :
    radius B d + exp (-(B^2)) = radius B (d+1) := by
  rw [radius,radius,Nat.cast_succ]
  ring

lemma next_mass (B : ℝ) (d : ℕ) :
    massReq B d * exp (-(2*B^9)) = massReq B (d+1) := by
  rw [massReq,massReq,Nat.cast_succ,← exp_add]
  congr 1
  ring

theorem returns {I : Box} {S : Frame d} {U : Fiber I d} {y : Pt I.n}
    (ord : Ordinary C) (hc : (C:ℝ) ≤ B) (hb : 100 ≤ B)
    (hn : (I.n:ℝ) ≤ B) (hd : (d:ℝ) ≤ B) (hs : Supported S U (B^3))
    (hi : I.Long (sideReq B S.free.card)) (hy : y ∈ I.sites) (hz : value U.C y = 0) :
    massReq B S.free.card ≤ avg I.sites (fun x => testZero (value U.C x) (radius B S.free.card)) := by
  have hr : exp (-(2*B)) ≤ radius B S.free.card :=
    le_add_of_nonneg_right (by positivity)
  rcases detect I.present (value U.C) hb hd hr with h|⟨b,hb',ha⟩
  · apply le_trans _ h
    exact exp_monotone (neg_le_neg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨T,J,j,V,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := return_step ord hc hb hn hd hs hi hy hz hb' ha
  have hm := returns (I:=J) (S:=T) (U:=V) (y:=0) ord hc hb (by rwa [h₂]) hd h₅ h₄ J.origin h₆
  rw [← h₁,← next_mass,← next_radius]
  exact j.avg_lb h₃ (fun _ _ => test_nonneg _ _) (fun x hx => test_move (h₇ x hx) le_rfl)
    (show 0 ≤ massReq B T.free.card from (exp_pos _).le) hm
termination_by S.free.card
decreasing_by omega

lemma at_value {n : ℕ} (A : Fin d → Quad n) (x y : Pt n) (h : s ≤ r) :
    testZero (value (move A (value A x)) y) s ≤ returnSite A x r y := by
  have hh : 0 ≤ returnSite A x r y := by unfold returnSite; split <;> norm_num
  unfold testZero
  split
  next he =>
    have hc : bounds (value A x) (value A y) r := by
      intro i
      obtain ⟨z,hz⟩ := he i
      apply Grid.close.symm
      exact ⟨z,by simpa only [value,move,Quad.minus_eval] using hz.trans h⟩
    simp only [returnSite,ite_eq_left hc,le_refl]
  next => exact hh

theorem Ordinary.feasible (ord : Ordinary C) (hc : 100 ≤ C) : Feasible C := by
  intro B I d A x r hC hn hd hi hx hr _
  have hb : 100 ≤ B := (by exact_mod_cast hc : (100:ℝ) ≤ C).trans hC
  obtain ⟨h₁,h₂,h₃⟩ := endpoints hb hd
  let P := move A (value A x)
  have h₄ : value (Fiber.full I P).C x = 0 := by
    funext i
    simp [value,Fiber.full,P,move]
  have he : (Frame.start d).free.card = d := by simp [Frame.start]
  have h₅ : I.Long (sideReq B (Frame.start d).free.card) := by
    rw [he]
    exact fun i => h₂.trans (hi i)
  have ht := returns ord hC hb hn hd (Supported.start P (by positivity)) h₅ hx h₄
  rw [he] at ht
  exact (h₃.trans ht).trans (avg.mono (fun y _ => at_value A x y (h₁.trans hr)))

end DK
end FourTerm
