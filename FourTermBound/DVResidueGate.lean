module

public import FourTermBound.DVGate
public import FourTermBound.DVGatePay

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DT

variable {s h n a l j d g : ℕ} {x t μ : ℝ} {R : Blocks n a l} {V : Progressions n}
    {N : Vec a} {L : Blocks s h l} {J : Progressions s} {M : Vec h}

theorem extract (hR : Slice x t R V N) (hL : Slice x t L J M)
    (hj : J.step = V.step) (hg : 0 < g) (hg' : (g:ℝ) ≤ exp (x^200))
    (hx : 100 ≤ x) (hd : ((j+d:ℕ):ℝ) ≤ x) (hμ : 0 < μ)
    {Y : Finset (Pt j)} {β : Pt j → Pt d} {gate : Gate j d s n} {f : Pt j → Pt s → Pt n → ℝ}
    (hf : μ * exp (-(x^210)) ≤ mean Y J V (gated (V.step*g) β gate f)) :
    ∃ (J' : Progressions s) (V' : Progressions n) (m : ℕ) (r : Pt j) (t' : Pt d),
      Actual x t L J' M ∧ Actual x t R V' N ∧ 0 < m ∧ log m ≤ x^250 ∧
      μ * exp (-(x^250)) < avg Y (fun i =>
        if Matches m i r ∧ Matches m (β i) t' then
          avg J'.support (fun u => avg V'.support (f i u)) else 0) := by
  let m := V.step*g
  have hm : 0 < m := Nat.mul_pos V.positive hg
  have h₀ := step_cost hx hR.step hg'
  have h₁ : (m:ℝ) ≤ exp (x^250) := h₀.trans
    (exp_monotone (pow_le_pow_right₀ (by linarith only [hx]) (by decide)))
  have h₂ := (site_cost hx h₀ hd hμ).trans_le hf
  obtain ⟨J',V',z,w,hJ,hV,hu,hv,he⟩ := split_inputs hR hL hj hg h₁ h₂
  have ht : (m:ℝ)^(j+d)*(μ*exp (-(x^250))) <
      avg Y (fun i => if gate (rems m i) (rems m (β i)) z w then
          avg J'.support (fun u => avg V'.support (f i u)) else 0) :=
    he.trans_eq (avg.congr fun i _ => fixed_inputs m β gate f hu hv i)
  obtain ⟨r,t',hr⟩ := split_sites hm Y β
    (fun i => avg J'.support (fun u => avg V'.support (f i u)))
    (fun i b => gate i b z w) (mul_pos hμ (exp_pos _)) ht
  exact ⟨J',V',m,r,t',hJ,hV,hm,(log_le_iff_le_exp (by positivity)).mpr h₁,hr⟩

end DT
end FourTerm
