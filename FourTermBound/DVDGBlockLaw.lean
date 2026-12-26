module

public import FourTermBound.DVDGRow
public import FourTermBound.DVPairProportion
public import FourTermBound.DVSampleRanges

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

lemma target_product (I : Box) (v : Padded I) (D : ℕ) (U : Fin I.n → ℕ) (z : Pair) :
    (@Finset.filter _ (fun V => shift I D V z = v) (fun _ => Classical.propDecidable _) (columns U)) =
    Fintype.piFinset (fun i => targets (U i) D z (v i)) := by
  ext V
  simp only [columns,targets,mem_filter,Fintype.mem_piFinset,shift,funext_iff,pad_apply,
    displacement,forall_and]

lemma enough_width (hr : Ranges I J N U b) (i : Fin I.n) : N ≤ U i := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hr.toSides.nonzero
  exact Nat.cast_le.mp ((le_self_pow₀ hp (by decide)).trans (many_choices hr i))

lemma block_ratio (hr : Ranges I J N U b) (hd : 0 < D)
    (hR : b ≤ R) (hz : primitive N (level R) z) (h : safe N D z) (v : Padded I) :
    ratio (columns U) (fun V => shift I D V z) v ≤ exp (10*b*R) := by
  have hc (i : Fin I.n) := row_cost hz hr.toSides.nonzero (enough_width hr i) (level_pos R)
    (level_upper (hr.large.trans hR)) hr.large hR (hr.lower i) h hd (I.pos i) (hr.upper i) (v i)
  have he := prod_le_prod₀ (s:=univ)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun i _ => hc i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← exp_nat_mul] at he
  rw [ratio,div_le_iff₀ (by exact_mod_cast card_pos.mpr (column_pos U) :
    (0:ℝ) < (columns U).card),target_product I v D U z,padded_card,Fintype.card_piFinset,columns,
    Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,Nat.cast_prod]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  apply exp_monotone
  linarith only [mul_le_mul_of_nonneg_right hr.dim_bound
    (show 0 ≤ R by linarith only [hr.large,hR])]

theorem spread (hr : Ranges I J N U b) (hd : 0 < D)
    (hR : b ≤ R) (hn : R ≤ log N)
    (hs : s.Nonempty) (hm : (N:ℝ)^2 ≤ exp (R/4)*s.card)
    (hy : ∀ i ∈ s, ∀ j ∈ s, safe N D (i-j)) :
    Spread s (columns U) (shift I D) (exp (-(R/2))) (exp (10*b*R)) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hr.toSides.nonzero
  have he : ∀ i ∈ s, ∀ j ∈ s, i-j ∈ square N := by
    intro i hi j hj
    have hw := hy i hi j hj
    exact mem_product.mpr
      ⟨band_abs.mpr ((Nat.le_mul_of_pos_left _ hd).trans hw.1),
       band_abs.mpr ((Nat.le_mul_of_pos_left _ hd).trans hw.2)⟩
  apply spread_of_ratio (good:=fun i j => primitive N (level R) (i-j))
    hs (column_pos U) (exp_pos _).le
    (proportion (hr.large.trans hR) ((le_log_iff_exp_le hp).mp hn) hm he)
  intro i hi j hj hg v
  simp only [shift_delta]
  exact block_ratio hr hd hR hg (hy i hi j hj) v

end DG
end FourTerm
