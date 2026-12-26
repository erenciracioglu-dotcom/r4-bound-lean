module

public import FourTermBound.DVDHCount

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


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

variable {P : DI.Sample.Path n J.n} {g : Orbit n A.d A.k} {Q : Exterior V H A.d A.k}
  {v : Vec A.k}

def served (A : DI.Item) (g : Orbit n A.d A.k) (w : Pt n → ℝ) (b H : ℝ)
    (o : OptionSet A m) (P : DI.Sample.Path n m) :=
  exp (-b)/4 ≤ carried A (placed A.F H o.1 g) o.2 w P

include hh hv in
lemma related.served (hn : (J.n:ℝ) ≤ b) (hf : Data A.F b) (hw : ∀ x, |w x| ≤ 1)
    (h : related A V b H w g P) :
    ∃ o ∈ options hh A V, served A g w b H o P := by
  obtain ⟨Q,v,hv',ht⟩ := h.score hh hw
  have hp := (period hh.large Q.bound).le
  have hl : 0 < Q.q^2 := pow_pos Q.pos _
  obtain ⟨j,hj,x,hx,hs⟩ := locate hh hv hn hf hw hv' ht (plan V hl hh.many hp)
  exact ⟨(j,_),mem_product.mpr ⟨hj,listed hh.many hl hp V hx⟩,hs⟩

include hh in
lemma small_options (hd : J.n = 32) (hf : Data A.F b) {s : ℝ} (hr : 1 ≤ r)
    (he : 100*r ≤ s) :
    ((options hh A V).card:ℝ)*exp (-s) < exp (-r) := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (finite_price hh V hf) (exp_pos _).le)
  rw [← exp_add,exp_lt_exp,hd,Nat.cast_ofNat]
  linarith only [hr,he]

lemma plenty (hb : 100 ≤ b) (hd : J.n = 32) (hf : Data A.F b) :
    ((options (budget_bound hb) A V).card:ℝ)*exp (-(b^200000)) < exp (-(b^190000)) :=
  small_options (budget_bound hb) hd hf (one_le_pow₀ (by linarith only [hb]))
    (power_step hb (by decide))

lemma expand_slice (h : DI.Slice r J V) (he : r ≤ c) : DI.Slice c J V :=
  ⟨h.subset,h.step.trans (exp_monotone he),fun i =>
    (mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg he)) (Nat.cast_nonneg _)).trans
      (h.length i)⟩

theorem common (hb : 100 ≤ b) (hd : J.n = 32) (hv : DI.Slice b J V)
    (hf : Data A.F b) (hw : ∀ x, |w x| ≤ 1) (R : Rule (DI.Sample.Path n J.n))
    (hs : exp (-(b^190000)) ≤ R.prob (related A V b (logBound b) w g)) :
    ∃ (g' : Orbit n A.d A.k) (S : Progressions J.n), DI.Slice (b^200000) J S ∧
      exp (-(b^200000)) ≤ R.prob (fun P => exp (-b)/4 ≤ carried A g' S w P) := by
  have hn : (J.n:ℝ) ≤ b := by rw [hd,Nat.cast_ofNat]; linarith only [hb]
  obtain ⟨o,ho,hp⟩ := Rule.pigeonhole (served A g w b (logBound b))
    (fun _ _ hh => related.served (budget_bound hb) hv hn hf hw hh)
    ((plenty hb hd hf).trans_le hs)
  exact ⟨placed A.F (logBound b) o.1 g,o.2,expand_slice (option_fits (budget_bound hb) hv ho)
    (pow_le_pow_right₀ (by linarith only [hb]) (by decide)),hp.le⟩

end DH
end FourTerm
