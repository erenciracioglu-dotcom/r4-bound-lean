module

public import FourTermBound.DVFejer
public import FourTermBound.DVReindex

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

open DJ
variable {F : Test d k} {g : Orbit n d k} {j : Pt k} {T : Vec d → ℂ}
  {P P' : Progressions n}

def gap (P P' : Progressions n) (f : Pt n → ℂ) :=
  ‖cavg P.support f - cavg P'.support f‖

lemma gap.large {f : Pt n → ℂ} (h : 2*r ≤ gap P P' f) :
    r ≤ ‖cavg P.support f‖ ∨ r ≤ ‖cavg P'.support f‖ := by
  unfold gap at h
  by_contra! hn
  linarith only [hn.1,hn.2,h,norm_sub_le (cavg P.support f) (cavg P'.support f)]

lemma gap.pick {ι : Type} {s : Finset ι} {f : Pt n → ℂ} {u : ι → Pt n → ℂ}
    (h : ∀ x ∈ P.support ∪ P'.support, ‖f x - ∑ i ∈ s, u i x‖ ≤ a)
    (hh : 2*a + s.card*r < gap P P' f) : ∃ i ∈ s, r ≤ gap P P' (u i) := by
  have h₁ := cavg.dist (f:=f) (g:=fun x => ∑ i ∈ s, u i x) P.present
    (fun x hx => h x (mem_union_left _ hx))
  have h₂ := cavg.dist (f:=f) (g:=fun x => ∑ i ∈ s, u i x) P'.present
    (fun x hx => h x (mem_union_right _ hx))
  have ha (V : Progressions n) :
      cavg V.support (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, cavg V.support (u i) := by
    simp only [cavg,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
  rw [ha] at h₁ h₂
  by_contra! hw
  have h₃ : ‖(∑ i ∈ s, cavg P.support (u i)) - ∑ i ∈ s, cavg P'.support (u i)‖ ≤
      s.card*r := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simpa only [sum_const,nsmul_eq_mul,gap] using
      sum_le_sum (s:=s) (fun i hi => (hw i hi).le)
  apply hh.not_ge
  unfold gap
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ s, cavg P.support (u i)) _).trans
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (∑ i ∈ s, cavg P.support (u i))
    (∑ i ∈ s, cavg P'.support (u i)) (cavg P'.support f)
  rw [norm_sub_rev (cavg P'.support f)] at h₂
  linarith only [h₁,h₂,h₃,h₄]

theorem select_mode (E : DJ.Expansion F b) (hb : 100 ≤ b)
    (hh : 10*exp (-(b^4)) ≤ gap P P' (fun x => (g.test F x:ℂ))) :
    ∃ j ∈ E.rows, 2*exp (-(2*b^6)) ≤ gap P P' (modeValue g j (E.T j)) := by
  apply gap.pick (s:=E.rows) (f:=fun x => (g.test F x:ℂ))
    (u:=fun j => modeValue g j (E.T j)) (fun x _ => E.approx (g.X x) (g.Z x))
  apply lt_of_lt_of_le _ hh
  have he : exp (b^6)*exp (-(2*b^6)) ≤ exp (-(b^4)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide : 4 ≤ 6)]
  linarith only [(mul_le_mul_of_nonneg_right E.count (exp_pos (-(2*b^6))).le).trans he,
    exp_pos (-(b^4))]

end DE
end FourTerm
