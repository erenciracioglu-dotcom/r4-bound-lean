module

public import FourTermBound.DVDCAffineLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open Grid
variable {G : Type} [AddCommGroup G] {χ χ' : G → ℂ} {n m : ℕ}

variable {Γ : G → Vec m} {φ : Vec m → ℝ} {p K : ℝ} {T : G → ℝ}

def LogControl.test (h : LogControl K φ) : Test m 0 where
  G := ⟨0,fun _ j => Fin.elim0 j⟩
  F x _ := φ x
  cap x _ := ⟨(h.pos x).le,h.cap x⟩
  invariant x _ b _ := h.period x b

lemma rank (hp : 10 ≤ p) (hK : 0 ≤ K)
    (hb : (m:ℝ)*log (2+p+m+K) ≤ p) :
    (m:ℝ) ≤ 2*p ∧ (m = 0 ∨ K ≤ exp p) := by
  have ht : 2 ≤ (2+p+m+K) := by linarith only [hp,hK,Nat.cast_nonneg (α:=ℝ) m]
  have hl : 1/2 ≤ log (2+p+m+K) := by
    have hx := log_le_sub_one_of_pos (show 0 < (2+p+m+K)⁻¹ by positivity)
    rw [log_inv,← one_div] at hx
    linarith only [hx,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ht]
  constructor
  · linarith only [hb,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)]
  by_cases hm : m = 0
  · exact Or.inl hm
  right
  have he : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hu := (le_mul_of_one_le_left (by linarith only [hl]) he).trans hb
  exact (show K ≤ 2+p+m+K by linarith only [hp,he]).trans
    ((log_le_iff_le_exp (by positivity)).mp hu)

lemma LogControl.data (h : LogControl K φ) (hp : 10 ≤ p)
    (hb : (m:ℝ)*log (2+p+m+K) ≤ p) : Data h.test (2*p) := by
  obtain ⟨hd,hm⟩ := rank hp h.nonneg hb
  refine ⟨by linarith only [hp],hd,by simp; linarith only [hp],fun j => Fin.elim0 j,?_⟩
  intro x y z w r hr _ _ _ _ hx _
  change |φ x-φ y| ≤ _
  rcases hm with rfl|hk
  · rw [Subsingleton.elim x y,sub_self,abs_zero]
    positivity
  exact (h.loss _ _ _ hr hx).trans
    (mul_le_mul_of_nonneg_right (hk.trans (exp_monotone (by linarith only [hp]))) hr)

theorem Torus.encode (ht : Torus p T) (hp : 10 ≤ p) (P : Pt n →+ G) :
    ∃ (m : ℕ) (F : Test m 0) (g : Orbit n m 0), Data F (2*p) ∧
      ∀ x, g.test F x = T (P x) := by
  obtain ⟨m,K,φ,Γ,hb,h,hΓ,rfl⟩ := ht
  obtain ⟨X,hX,hp'⟩ := phase_lift hΓ P
  refine ⟨m,h.test,⟨X,0,hX,fun j => Fin.elim0 j⟩,h.data hp hb,fun x => ?_⟩
  change φ (X x) = φ (Γ (P x))
  obtain ⟨b,hb⟩ := hp' x
  rw [hb,h.period]

end DC
end FourTerm
