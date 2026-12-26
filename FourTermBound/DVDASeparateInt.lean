module

public import FourTermBound.DVDALift
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

open DG.Model

def Separates (G : Type) [AddCommGroup G] := ∀ x : G, x ≠ 0 → ∃ L : G →+ ℤ, L x ≠ 0

lemma separated (n : ℕ) : Separates (PairInt n) := by
  intro x hx
  by_contra! hn
  apply hx
  apply Prod.ext
  · funext i
    exact hn ⟨⟨fun x => x.1 i,rfl⟩,fun _ _ => rfl⟩
  funext i
  exact hn ⟨⟨fun x => x.2 i,rfl⟩,fun _ _ => rfl⟩

def Detects (T : Finset G) (L : G →+ ℤ) := ∀ z ∈ T, L z = 0 → z = 0

lemma finite_bound (T : Finset G) (L : G →+ ℤ) :
    ∃ k : ℕ, ∀ x ∈ T, (L x).natAbs < k := by
  refine ⟨T.sup (fun z => (L z).natAbs) + 1,fun x hx => ?_⟩
  exact Nat.lt_succ_of_le (le_sup (f:=fun z => (L z).natAbs) hx)

lemma no_cancel {x y : ℤ} {k : ℕ} (hk : x.natAbs < k) (he : x+k*y = 0) :
    x = 0 ∧ y = 0 := by
  have h : x = -((k:ℤ)*y) := eq_neg_of_add_eq_zero_left he
  rw [h,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at hk
  have hy : y = 0 := by
    by_contra hn
    exact hk.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn))
  exact ⟨by simpa [hy] using h,hy⟩

theorem detect (h : Separates G) (T : Finset G) : ∃ L, Detects T L := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp [Detects]⟩
  | @insert x T _ ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases hx : x = 0
    · refine ⟨L,fun z hz he => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      exact hL _ hz he
    obtain ⟨H,hH⟩ := h x hx
    obtain ⟨k,hk⟩ := finite_bound (insert x T) L
    refine ⟨L+k • H,fun z hz he => ?_⟩
    rw [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,nsmul_eq_mul] at he
    obtain ⟨hl,hh⟩ := no_cancel (hk z hz) he
    rcases mem_insert.mp hz with rfl|hz
    · exact (hH hh).elim
    exact hL _ hz hl

theorem modulus (h : Detects T L) (q : ℕ) :
    ∃ p, Nat.Prime p ∧ q ≤ p ∧ ∀ z ∈ T, z ≠ 0 → (L z:ZMod p) ≠ 0 := by
  obtain ⟨k,hk⟩ := finite_bound T L
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (k+q)
  refine ⟨p,hprime,by omega,fun z hz hn he => hn (h z hz ?_)⟩
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    (by rw [Int.natAbs_natCast]; exact (hk _ hz).trans_le (by omega))

end DA.Model
end FourTerm
