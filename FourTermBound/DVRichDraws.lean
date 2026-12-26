module

public import FourTermBound.DVValidWidths

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

lemma reserve (hb : 1000000 ≤ b) (hn : (n:ℝ) ≤ b) :
    64000*(n:ℝ)*exp (-b) ≤ exp (-(b/4)) := by
  have hs : 256000 ≤ exp (b/2) := by linarith only [hb,add_one_le_exp (b/2)]
  have ht : (n:ℝ) ≤ 4*exp (b/4) := by linarith only [hn,add_one_le_exp (b/4)]
  have h : 64000*(n:ℝ) ≤ exp (b/2) * exp (b/4) := by
    linarith only [ht,mul_le_mul_of_nonneg_right hs (exp_pos (b/4)).le]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

lemma space (hb : 1000000 ≤ b) (h0 : 0 < n) (hn : (n:ℝ) ≤ b)
    (ha : exp (-(b/4)) ≤ c*a) :
    64*exp (-b) ≤ rate n c a ∧ exp (-b) ≤ c*a/4 := by
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast h0
  have hh := (reserve hb hn).trans ha
  constructor
  · rw [rate,le_div_iff₀ (by positivity)]
    linarith only [hh]
  linarith only [hh,mul_le_mul_of_nonneg_right (show 4 ≤ 64000*(n:ℝ) by
    linarith only [hu]) (exp_pos (-b)).le]

lemma common_mass {z : ℝ} (hb : 1000000 ≤ b) (ha : exp (-(b/4)) ≤ c*a)
    (hz : z^6 ≤ b/4) :
    exp (z^6)*exp (-b) < c*a/2 := by
  rw [← exp_add,lt_div_iff₀ (by norm_num)]
  apply lt_of_lt_of_le _ ha
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (show 2 < exp (b/4) by linarith only [hb,add_one_le_exp (b/4)]) (exp_pos _))
  rw [← exp_add,exp_le_exp]
  linarith only [hb,hz]

theorem draw (hs : Sides J N) (hb : 1000000 ≤ b)
    (h0 : 0 < I.n) (hn : (I.n:ℝ) ≤ b)
    (hl : b^200000 ≤ log N) (hi : I.Long (100*log N))
    (hc : 0 < c) (hc' : c ≤ 1) (hf : Sparse I f)
    (ha : exp (-(b/4)) ≤ c*avg I.sites f) :
    ∃ U, Ranges I J N U b ∧
      c*avg I.sites f/2 ≤ (rule I J.n U).prob (good I J f c) := by
  have ha0 : 0 < avg I.sites f := pos_of_mul_pos_right ((exp_pos _).trans_le ha) hc.le
  have ha1 := avg.bound (f:=f) (s:=I.sites) ⟨_,I.origin⟩ fun x hx => (hf.bounds x hx).2
  obtain ⟨he,he',hh⟩ := rate_cost h0 hc hc' ha0 ha1
  obtain ⟨hr,hx⟩ := space hb h0 hn ha
  obtain ⟨hu,hv⟩ := certified hs (by linarith only [hb] : 100 ≤ b) hn hl hi hr he'
  exact ⟨_,hu,enough hu hf h0 hc' he (by linarith only [he']) hx hh hv⟩

end DI.Sample
end FourTerm
