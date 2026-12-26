module

public import FourTermBound.DVDFAccurate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


variable {I J : Box} {N : ℕ} {W : Progressions I.n} {T : Progressions J.n}
  {A : Fin I.n → ℕ} {f e : Pt I.n → ℝ}

variable {H k : ℕ} {ε : ℝ}

lemma label_budget (hb : 1000 ≤ B) : (Fintype.card (Index B):ℝ) ≤ exp (B^2) := by
  apply (Nat.cast_le.mpr (count_labels _)).trans
  exact (ceiling_bound (by linarith only [hb])).trans
    (exp_monotone (by nlinarith only [hb]))

lemma Wide.card (h : Wide n m U V B) (hq : (q:ℝ) ≤ exp (101*B)) :
    ((roads n m q).card:ℝ) ≤ exp (B^2) ∧ ((cube n q).card:ℝ) ≤ exp (B^2) := by
  have hb := h.large
  have hn : 101*(n:ℝ) ≤ B := by linarith only [h.dim,Nat.cast_nonneg (α:=ℝ) n]
  simp only [roads,card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    cube_card,Nat.cast_mul,Nat.cast_pow]
  have he k := pow_le_pow_left₀ (Nat.cast_nonneg _) hq k
  constructor
  · apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (he m) n) (he n)
      (by positivity) (by positivity)).trans
    rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,h.params,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right h.dim (show 0 ≤ B by positivity),
      show 0 ≤ (n:ℝ)*B by positivity]
  apply (he n).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ B by positivity)]

lemma atom_cost {α : Type} {F : Finset α} (hf : (F.card:ℝ) ≤ exp (B^2))
    (x : α) (hx : x ∈ (uniform F).atoms) :
    exp (-(B^2)) ≤ (uniform F).mass x := by
  rw [exp_neg]
  exact inv_anti₀ (by exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨x,hx⟩)) hf

theorem Wide.site (h : Wide n m U V B) :
    Precision (sites n (radix B)) (uniform V.box.sites) (observation (radix B)) B 2 := by
  have hf := choose_family h.lower
  refine ⟨h.lower,site_full hf.toSystem n,label_budget h.large,
    fun i => atom_cost (h.card (hf.length i)).2,?_⟩
  norm_num
  exact site_close h hf

theorem Wide.path (h : Wide n m U V B) :
    Precision (paths n m (radix B)) (uniform (choices m U ×ˢ V.box.sites))
      (fun A i => reduce (radix B i) A) B 2 := by
  have hf := choose_family h.lower
  refine ⟨h.lower,fun i => full (roads_present _ _ (hf.pos i)),label_budget h.large,
    fun i => atom_cost (h.card (hf.length i)).1,?_⟩
  norm_num
  exact path_close h hf


end DF.Residues
end FourTerm
