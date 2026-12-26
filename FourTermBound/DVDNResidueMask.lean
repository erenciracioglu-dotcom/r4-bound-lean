module

public import FourTermBound.DVDNLiftInteger

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace Chart
variable (A : Chart p w U)
variable {q : ℕ}

variable {Ψ : A.Coeff → ℝ}

def Agrees (q : ℕ) (X Y : A.Coeff) :=
  ∀ s t j, (A.beta X s t j:ZMod q) = (A.beta Y s t j:ZMod q)

def Depends (q : ℕ) (E : A.Coeff → Prop) :=
  ∀ X Y, A.Agrees q X Y → (E X ↔ E Y)

def mask (Ψ : A.Coeff → ℝ) (E : A.Coeff → Prop) (X : A.Coeff) :=
  if E X then Ψ X/4 else 0

lemma mask_cap {b : ℝ} (h : DM.Profile Ψ 2 b) (E : A.Coeff → Prop) (X : A.Coeff) :
    0 ≤ A.mask Ψ E X ∧ A.mask Ψ E X ≤ exp b/4 := by
  unfold mask
  split
  · exact ⟨div_nonneg (h.cap _).1 (by norm_num),
      div_le_div_of_nonneg_right (h.cap _).2 (by norm_num)⟩
  exact ⟨le_rfl,by positivity⟩

lemma coarsen {X Y : A.Coeff} {r : ℝ} (h : DM.congruent (2*q) X Y r) :
    DM.congruent 2 X Y r := by
  intro s t j
  obtain ⟨a,ha⟩ := h s t j
  refine ⟨q*a,?_⟩
  rw [Nat.cast_mul,mul_assoc] at ha
  rwa [Int.cast_mul,Int.cast_natCast]

/-- Every bounded event on the lift residues inherits regularity,
at a fixed factor of four in the normalization. -/
theorem regular_mask {b : ℝ} (h : DM.Profile Ψ 2 b)
    (ht : ∀ X, 0 < Ψ X → A.charted X) {E : A.Coeff → Prop} (he : A.Depends q E) :
    DM.Profile (A.mask Ψ E) (2*q) b := by
  refine ⟨fun X => ⟨(A.mask_cap h E X).1,(A.mask_cap h E X).2.trans
    (div_le_self (exp_pos _).le (by norm_num))⟩,?_⟩
  intro X Y r hr hx
  by_cases hl : r ≤ 1/4
  · have hb := h.lip X Y r hr (A.coarsen hx)
    have hh : |A.mask Ψ E X - A.mask Ψ E Y| ≤ |Ψ X - Ψ Y|/4 := by
      by_cases hy : 0 < Ψ Y
      · have hxy := he X Y (A.beta_mod hr hl hx (ht Y hy))
        simp only [mask,hxy]
        split
        · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
        simp only [sub_zero,abs_zero]
        positivity
      have hz := (le_of_not_gt hy).antisymm (h.cap Y).1
      simp only [mask,hz,zero_div,ite_self,sub_zero]
      split
      · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      rw [abs_zero]
      positivity
    exact hh.trans ((div_le_self (abs_nonneg _) (by norm_num)).trans hb)
  obtain ⟨h₁,h₂⟩ := A.mask_cap h E X
  obtain ⟨h₃,h₄⟩ := A.mask_cap h E Y
  have hh := mul_le_mul_of_nonneg_left (not_le.mp hl).le (exp_pos b).le
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hh]

end Chart
end DN
end FourTerm
