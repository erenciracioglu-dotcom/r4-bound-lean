module

public import FourTermBound.DVAmp
public import FourTermBound.DVPhaseSlope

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

open Pack
variable {u : Pt k} {ν μ : Vec a} {r w : ℝ}

def Observed (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (b r : ℝ) (u : Pt k) (ν : Vec a) :=
  ∃ T, Mode F b u T ∧ exp (-r) ≤ ‖cavg U.box.sites (testWave R U g u T ν)‖

lemma Observed.of_mem {T : Vec d → ℂ} {m : Pt a} (ht : Mode F b u T)
    (hm : m ∈ above (mesh M) (coeff R U g M u T) r) :
    Observed R U F g b r u (freq M m) := by
  refine ⟨T,ht,?_⟩
  rw [← coeff_eq]
  exact (mem_filter.mp hm).2

lemma Observed.pack {α : Type} {S : Finset α} {D : α → Pt n} {p : α → Pt d}
    (hh : Observed R U F g b r u ν) (h : Input C b R U F N) (hr : b^10 ≤ r) (hw : r ≤ w)
    (hne : S.Nonempty) (hD : ∀ i ∈ S, Fits U.box (D i))
    (hρ : ∀ i ∈ S, Bounded (rem (U.reindex g) (D i) (p i)) (tiny w)) :
    ∃ W ⊆ S, W.Nonempty ∧ (S.card:ℝ) ≤ exp (10*r)*W.card ∧
      ∃ v : Vec n, ∀ j ∈ W, load U.box (v-Pack.slope (phase R U g F u ν (D j) (p j))) ≤
        exp (10*r) := by
  obtain ⟨T,ht,hb⟩ := hh
  exact ht.packed h hr hw hb hne hD hρ

lemma two_cost (h : Input C b R U F N) (hr : b^10 ≤ r) {x y : Vec n}
    (hx : load U.box x ≤ exp (10*r)) (hy : load U.box y ≤ exp (10*r)) :
    load U.box (x-y) ≤ exp (21*r) := by
  have hn := h.n_le.trans (h.r_size hr).2.1
  have he : (2:ℝ)^U.box.n ≤ exp r := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by
      linarith only [add_one_le_exp 1]) _)
    rw [← exp_nat_mul,exp_le_exp,mul_one]
    exact hn
  apply (load_sub U.box x y).trans
  apply le_trans (mul_le_mul (mul_le_mul he hx (prod_nonneg fun _ _ => (Pack.pos _ _).le)
    (exp_pos _).le) hy (prod_nonneg fun _ _ => (Pack.pos _ _).le) (by positivity))
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only

def pairedLoad (R : Blocks n a l) (U : Progressions n) (i : Fin a) (θ : ℝ) (τ : Vec l)
    (s : Pt l) := ∏ j, amp (U.len (R.y i j)) (s j * θ + τ j)

def pairBudget (d : ℕ) (r : ℝ) := 21*(1+d)*r

lemma two_size {p s t w : ℕ} (h₀ : (p:ℝ) ≤ exp (d*(21*r)) * s)
    (h₁ : (s:ℝ) ≤ exp (10*r)*t) (h₂ : (t:ℝ) ≤ exp (10*r)*w) (hr : 0 ≤ r) :
    (p:ℝ) ≤ exp (pairBudget d r) * w := by
  apply h₀.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)) (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp,pairBudget]
  linarith only [hr]

theorem two_observed (h : Input C b R U F N) (hr : b^10 ≤ r)
    (hν : Observed R U F g b r u ν) (hμ : Observed R U F g b r u μ) (i : Fin a) :
    ∃ W ⊆ (R.xBox U i).sites,
      (((R.xBox U i).sites.card):ℝ) ≤ exp (pairBudget d r)*W.card ∧
      ∃ τ : Vec l, ∀ s ∈ W, pairedLoad R U i ((U.step:ℝ)^2 * (ν i-μ i)) τ s ≤ exp (21*r) := by
  obtain ⟨t,ht,S,hS,hne,hs,p,hp⟩ :=
    horizontal_cell (U.reindex g) (R.xBox U i).present (R.xShift i) (h.r_size hr).1
  let D (s : Pt l) := R.xShift i s - R.xShift i t
  have hd (s) (hs : s ∈ S) : Fits U.box (D s) := R.x_fits (hS hs) ht
  obtain ⟨V,hV,hv,hs₁,v,hv'⟩ := hν.pack h hr le_rfl hne hd hp
  obtain ⟨W,hW,_,hs₂,w,hw'⟩ := hμ.pack (D:=D) (p:=p) h hr le_rfl hv
    (fun s h => hd s (hV h)) (fun s h => hp s (hV h))
  let θ := (U.step:ℝ)^2 * (ν i-μ i)
  let τ (j : Fin l) := w (R.y i j) - v (R.y i j) - (t j:ℝ)*θ
  refine ⟨W,hW.trans (hV.trans hS),two_size hs hs₁ hs₂
    (by linarith only [(h.r_size hr).1]),τ,?_⟩
  intro s hsw
  let x := w - Pack.slope (phase R U g F u μ (D s) (p s))
  let y := v - Pack.slope (phase R U g F u ν (D s) (p s))
  have hxy : load U.box (x-y) ≤ exp (21*r) :=
    two_cost h hr (hw' s hsw) (hv' s (hW hsw))
  apply le_trans _ ((load_y R U (x-y) i).trans hxy)
  apply le_of_eq
  apply prod_congr rfl
  intro j _
  congr 1
  simp only [x,y,τ,θ,Pi.sub_apply,slope_y,D,Int.cast_sub]
  erw [R.x_apply i s j,R.x_apply i t j]
  ring

end DJ
end FourTerm
