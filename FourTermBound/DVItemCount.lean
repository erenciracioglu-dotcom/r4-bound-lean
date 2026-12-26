module

public import FourTermBound.DVLawCount
public import FourTermBound.DVDIUniform

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

variable (hR : 100 ≤ R)

def items (hR : 100 ≤ R) (G : Law d k) : Finset Item :=
  (centers d k R).attach.image fun z => ⟨d,k,normalized G hR z⟩

def block (hR : 100 ≤ R) (d k : ℕ) : Finset Item :=
  (laws d k R).biUnion (items hR)

def dims (R : ℝ) : Finset ℕ := range (⌊R⌋₊+1)

def family (hR : 100 ≤ R) : Finset Item :=
  (dims R).biUnion fun d => (dims R).biUnion fun k => block hR d k

lemma dim_mem : d ∈ dims R ↔ (d:ℝ) ≤ R ∨ d = 0 := by
  rw [dims,mem_range,Nat.lt_succ_iff]
  constructor
  · intro h
    by_cases he : 0 ≤ R
    · exact Or.inl ((Nat.cast_le.mpr h).trans (Nat.floor_le he))
    rw [Nat.floor_of_nonpos (le_of_not_ge he)] at h
    exact Or.inr (by omega)
  rintro (h|rfl)
  · exact Nat.le_floor h
  · exact Nat.zero_le _

lemma family_mem (hg : Eligible G R) (z : ↥(centers d k R)) :
    (⟨d,k,normalized G hR z⟩ : Item) ∈ family hR := by
  exact mem_biUnion.mpr ⟨d,dim_mem.mpr (.inl hg.hd),
    mem_biUnion.mpr ⟨k,dim_mem.mpr (.inl hg.hk),mem_biUnion.mpr ⟨G,
      law_mem hg,mem_image_of_mem _ (mem_attach _ z)⟩⟩⟩

lemma unite {α : Type} {s : Finset α} {L : α → Finset Item} {u v : ℝ}
    (hs : (s.card:ℝ) ≤ exp u)
    (ht : ∀ i ∈ s, ((L i).card:ℝ) ≤ exp v) :
    ((s.biUnion L).card:ℝ) ≤ exp (u+v) := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,exp_add]
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (exp_pos _).le

include hR
lemma dim_le (h : d ∈ dims R) : (d:ℝ) ≤ R := by
  rcases dim_mem.mp h with h|rfl
  · exact h
  rw [Nat.cast_zero]
  linarith only [hR]

lemma card_dims : ((dims R).card:ℝ) ≤ exp R := by
  rw [dims,card_range,Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (Nat.floor_le (by linarith only [hR] : 0 ≤ R)) 1).trans
    (add_one_le_exp _)

lemma card_block (hd : (d:ℝ) ≤ R) (hk : (k:ℝ) ≤ R) :
    ((block hR d k).card:ℝ) ≤ exp (R^5+R^4) := by
  apply unite (card_laws hR hd hk)
  intro G _
  unfold items
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_attach]
  exact card_centers hR hd hk

theorem card_family : ((family hR).card:ℝ) ≤ exp (R^6) := by
  apply le_trans _ (exp_monotone (show R+(R+(R^5+R^4)) ≤ R^6 by
    have hh : 1 ≤ R := by linarith only [hR]
    linarith only [le_self_pow₀ hh (by decide : (5:ℕ) ≠ 0),
      pow_le_pow_right₀ hh (by decide : (4:ℕ) ≤ 5),
      mul_le_mul_of_nonneg_right (show 4 ≤ R by linarith only [hR])
        (pow_nonneg (by linarith only [hR] : 0 ≤ R) 5)]))
  exact unite (card_dims hR) fun _ hd => unite (card_dims hR) fun _ hk =>
    card_block hR (dim_le hR hd) (dim_le hR hk)

end DI.Cover
end FourTerm
