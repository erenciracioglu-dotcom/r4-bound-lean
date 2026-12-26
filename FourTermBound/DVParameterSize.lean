module

public import FourTermBound.DVCoprimeSides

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

structure Sides (J : Box) (N : ℕ) : Prop where
  dim : J.n = 32
  sides : ∀ j, J.H j ≤ N
  half : ∀ j, N ≤ 2*J.H j
  six : ∀ j, Nat.Coprime (J.H j) 6
  coprime : Pairwise (fun i j => Nat.Coprime (J.H i) (J.H j))

variable {L : ℕ}

lemma build (hL : 33 ≤ L) : Sides (parameters L) (span L) :=
  ⟨rfl,below L,twice hL,six L,pairwise L⟩

lemma Sides.count (h : Sides J N) : (J.sites.card:ℝ) ≤ (N:ℝ)^32 := by
  rw [J.card,Nat.cast_prod]
  have hu := prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (J.H i))
    (fun i _ => Nat.cast_le.mpr (h.sides i))
  simpa only [prod_const,card_univ,Fintype.card_fin,h.dim] using hu

lemma Sides.nonzero (h : Sides J N) : 0 < N := by
  let j : Fin J.n := ⟨0,by rw [h.dim]; decide⟩
  exact (J.pos j).trans_le (h.sides j)

lemma span_bound (hL : 33 ≤ L) : span L ≤ (3 * Nat.factorial 32) * L := by
  rw [span,Nat.mul_add,Nat.mul_assoc]
  have h := Nat.mul_le_mul_left (Nat.factorial 32) hL
  have hp := Nat.factorial_pos 32
  omega


lemma abstract_size (K : ℕ) (hb : 100 + (K:ℝ)*2 ≤ b) (L : ℕ)
    (hle : exp b ≤ L) (hlt : (L:ℝ) < exp b + 1)
    (N : ℕ) (hm : L ≤ N) (hm' : 33 ≤ L → N ≤ K * L) :
    33 ≤ L ∧ b ≤ log N ∧ log N ≤ 2*b := by
  have hn := Nat.cast_nonneg (α:=ℝ) K
  have hb' : 100 ≤ b := by linarith only [hb,hn]
  have hL : 33 ≤ L := by
    have h : 33 ≤ (L:ℝ) := by linarith only [hb',hle,add_one_le_exp b]
    exact_mod_cast h
  have hl : (L:ℝ) ≤ 2*exp b := by linarith only [hlt,add_one_le_exp b,hb']
  have hh : exp b ≤ N := hle.trans (Nat.cast_le.mpr hm)
  refine ⟨hL,(le_log_iff_exp_le ((exp_pos b).trans_le hh)).mpr hh,?_⟩
  rw [log_le_iff_le_exp ((exp_pos b).trans_le hh),two_mul,exp_add]
  have hy : (N:ℝ) ≤ (K:ℝ)*L := by exact_mod_cast hm' hL
  apply hy.trans
  apply (mul_le_mul_of_nonneg_left hl hn).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hb,add_one_le_exp b]) (exp_pos _).le

lemma size_bounds (hb : 100 + ((3*Nat.factorial 32:ℕ):ℝ)*2 ≤ b) :
    let L := ⌈exp b⌉₊
    33 ≤ L ∧ b ≤ log (span L) ∧ log (span L) ≤ 2*b := by
  intro L
  exact abstract_size _ hb L (Nat.le_ceil _) (Nat.ceil_lt_add_one (exp_pos b).le)
    (span L) ((wide L 0).trans (below L 0)) span_bound

end DI.Sample
end FourTerm
