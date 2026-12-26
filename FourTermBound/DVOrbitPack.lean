module

public import FourTermBound.DVOrbitStep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {u : Pt k} {T : Vec d → ℂ} {r w : ℝ}
open Pack

lemma output_quad (R : Blocks n a l) (U : Progressions n) (i : Fin a) :
    Quadratic (fun x => (output R U x i:ℝ)) := by
  simp only [output,Blocks.products,Int.cast_add,Int.cast_sum,Int.cast_mul]
  refine Quadratic.add ((Quadratic.const _).add (U.affine _).quadratic) ?_
  exact Quadratic.sum univ _ fun j => (U.affine _).product (U.affine _)

lemma phase_affine (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k) (F : Test d k)
    (u : Pt k) (ν : Vec a) (s : Pt n) (p : Pt d) :
    Affine (phase R U g F u ν s p) := by
  refine Affine.add (row_affine (step_affine F (U.reindex g) s p) u) ?_
  simp only [rowValue,Pi.sub_apply,Int.cast_sub]
  exact Affine.sum univ _ fun i => ((output_quad R U i).derivative s).mul_right _

lemma Input.n_le (h : Input C b R U F N) : (n:ℝ) ≤ b :=
  le_trans (by exact_mod_cast (show n ≤ n+d+k+10 by omega)) h.count

lemma Input.r_size (h : Input C b R U F N) (hr : b^10 ≤ r) :
    100 ≤ r ∧ b ≤ r ∧ b^5 ≤ r := by
  have hu : 1 ≤ b := by linarith only [h.data.large]
  have he := (pow_le_pow_right₀ hu (by decide : 2 ≤ 10)).trans hr
  exact ⟨by nlinarith only [h.data.large,he],(le_self_pow₀ hu (by decide : (10:ℕ) ≠ 0)).trans hr,
    (pow_le_pow_right₀ hu (by decide : 5 ≤ 10)).trans hr⟩

def tiny (w : ℝ) := exp (-(20*w))

lemma Data_cost (h : Data F b) (hw : 100 ≤ w) (hb : b ≤ w) (hb' : b^5 ≤ w) :
    motionCost b (tiny w) d k ≤ exp (-(10*w)) := by
  have he := add_one_le_exp w
  have h₁ : exp b ≤ exp w := exp_monotone hb
  have h₂ : exp (b^5) ≤ exp w := exp_monotone hb'
  have h₃ : (d:ℝ) ≤ exp w := by linarith only [h.horiz,hb,he]
  have h₄ : (k:ℝ) ≤ exp w := by linarith only [h.central,hb,he]
  have h₅ : 8 ≤ exp w := by linarith only [hw,he]
  unfold motionCost tiny
  apply le_trans (b:=exp w * exp (-(20*w)) +
    exp w * (exp w*(exp w*(exp w*(exp w*(exp w*exp (-(20*w))*1)))))) (by gcongr)
  simp only [mul_one,← exp_add]
  have h₆ : exp (w+-(20*w)) ≤ exp (-(10*w))/2 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
      (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hw]
  rw [← le_sub_iff_add_le']
  apply le_trans _ (show exp (-(10*w))/2 ≤ exp (-(10*w)) - exp (w+-(20*w)) by linarith only [h₆])
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
    (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [hw]

theorem Mode.packed {α : Type} {S : Finset α} {D : α → Pt n} {p : α → Pt d}
    (ht : Mode F b u T) (h : Input C b R U F N) (hr : b^10 ≤ r) (hw : r ≤ w)
    {ν : Vec a} (hb : exp (-r) ≤ ‖cavg U.box.sites (testWave R U g u T ν)‖)
    (hne : S.Nonempty) (hD : ∀ i ∈ S, Fits U.box (D i))
    (hρ : ∀ i ∈ S, Bounded (rem (U.reindex g) (D i) (p i)) (tiny w)) :
    ∃ W ⊆ S, W.Nonempty ∧ (S.card:ℝ) ≤ exp (10*r)*W.card ∧
      ∃ v : Vec n, ∀ j ∈ W, load U.box (v-slope (DJ.phase R U g F u ν (D j) (p j))) ≤
        exp (10*r) := by
  obtain ⟨hr',hb',hh⟩ := h.r_size hr
  refine Pack.packed (I:=U.box) (f:=testWave R U g u T ν) (D:=D)
    (P:=fun i => DJ.phase R U g F u ν (D i) (p i)) hne hr' (h.n_le.trans hb') hD
    (ht.wave_cap (g:=g) (R:=R) (U:=U) ν) hb
    (fun i => phase_affine R U g F u ν (D i) (p i)) ?_
  intro i hi x
  have he : tiny w ≤ 1 := exp_le_one_iff.mpr (by linarith only [hr',hw])
  refine (ht.phase (R:=R) (U:=U) (g:=g) h.data (exp_pos _).le he (hρ i hi) ν x).trans ?_
  apply (Data_cost h.data (hr'.trans hw) (hb'.trans hw) (hh.trans hw)).trans
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [hr',hw]

end DJ
end FourTerm
