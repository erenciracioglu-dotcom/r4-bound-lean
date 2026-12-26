module

public import FourTermBound.DVRationalAt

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

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}


open Smoothing
variable {u v : Pt J.n → Vec d} {C : ℝ}


def Slow (J : Box) (L : ℝ) (u : Pt J.n → Vec d) :=
  ∀ y ∈ J.sites, Bounded (u y) (exp L)

def LowLaw (G : Law d k) (L : ℝ) :=
  ∀ x y : Vec d, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Bounded x s → Bounded y t →
    Bounded (G.cross x y) (exp L*s*t)

lemma Slow.raise (h : Slow J L u) (hl : L ≤ B) : Slow J B u :=
  fun y hy i => (h y hy i).trans (exp_monotone hl)

lemma Slow.sub (h : Slow J L u) (h' : Slow J B v) (hl : L ≤ C) (hb : B ≤ C) :
    Slow J (C+1) (fun y => u y-v y) := by
  intro y hy i
  apply (abs_sub _ _).trans
  apply (add_le_add (h.raise hl y hy i) (h'.raise hb y hy i)).trans
  rw [exp_add,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le

lemma Slow.add (h : Slow J L u) (h' : Slow J B v) (hl : L ≤ C) (hb : B ≤ C) :
    Slow J (C+1) (fun y => u y+v y) := by
  intro y hy i
  apply (abs_add_le _ _).trans
  apply (add_le_add (h.raise hl y hy i) (h'.raise hb y hy i)).trans
  rw [exp_add,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le

lemma Slow.through {T : Vec d →ₗ[ℝ] Vec f} (h : Slow J L u) (ht : LowMap B T) :
    Slow J (B+L) (fun y => T (u y)) := by
  intro y hy
  rw [exp_add]
  exact ht.size _ _ (exp_pos _).le (h y hy)

lemma Slow.cross (h : Slow J L u) (h' : Slow J B v) (hg : LowLaw G C) :
    Slow J (C+L+B) (fun y => G.cross (u y) (v y)) := by
  intro y hy
  rw [exp_add,exp_add]
  exact hg _ _ _ _ (exp_pos _).le (exp_pos _).le (h y hy) (h' y hy)

lemma row_cap {p : Pt d} {x : Vec d} (hp : smallRow p L) (hx : Bounded x B)
    (hl : 0 ≤ L) : |rowValue p x| ≤ d*(L*B) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (i : Fin d) : |(p i:ℝ)*x i| ≤ L*B := by
    rw [abs_mul]
    exact mul_le_mul (hp i) (hx i) (abs_nonneg _) hl
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun i _ => h i)

lemma Slow.rows {M : DK.Frame d} (h : Slow J L u) (hm : (d:ℝ) ≤ B) (hg : M.good B) :
    Slow J (B+(B+L)) (fun y => rowsMap M (u y)) := by
  intro y hy i
  apply (row_cap (hg i) (h y hy) (exp_pos _).le).trans
  rw [exp_add,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hm,add_one_le_exp B]) (by positivity)

end DH
end FourTerm
