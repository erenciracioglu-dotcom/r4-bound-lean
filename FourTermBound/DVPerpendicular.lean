module

public import FourTermBound.DVPerpIndep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {r b : ℕ}

def FindWithin (m p e b : ℕ) (P : Pt m → Prop) :=
  ∀ (ι : Type) [Fintype ι] (L : ι → Pt m), Fintype.card ι ≤ b →
    ∃ x, ¬ Matches p x 0 ∧ Vanish (p^e) L x ∧ P x

theorem perpendicular (hp : p.Prime) (he : 0 < e)
    (F : Fin r → Form m) {P : Pt m → Prop} (h : FindWithin m p e (8*(r+1)) P)
    (n : ℕ) (hn : n ≤ 9) :
    ∃ V : Fin n → Pt m, Independent p V ∧ (∀ i, P (V i)) ∧
      ∀ l i j, i ≠ j → ((p^e:ℕ):ℤ) ∣ polar (F l) (V i) (V j) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun c _ i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨V,hV,hP,ho⟩ := ih (by omega)
    choose Y hY using fun i => hV.onto hp.pos (axis i)
    let L : (Fin n ⊕ Fin r × Fin n) → Pt m := Sum.elim Y
      (fun z => linear (symm (F z.1)) (V z.2))
    obtain ⟨x,hx,hl,ht⟩ := h _ L (by
      simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
      have h₀ := Nat.mul_le_mul_left r (show n ≤ 8 by omega)
      rw [mul_add,mul_one,mul_comm 8 r]
      omega)
    have ht' : Vanish p Y x := fun i =>
      (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ he.ne')).trans (hl (.inl i))
    refine ⟨cons x V,independent_add hp hx hY ht',?_,?_⟩
    · intro i
      refine Fin.cases ht (fun j => ?_) i
      simpa using hP j
    · intro l i j
      induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [cons_zero,cons_succ]
      · exact fun h => False.elim (h rfl)
      · next t => exact fun _ => hl (.inr (l,t))
      · next t => rw [polar_comm]; exact fun _ => hl (.inr (l,t))
      · next i j => exact fun h => ho l i j (fun he => h (congrArg Fin.succ he))

lemma unrestricted (hp : p.Prime) (e : ℕ) (hm : 17 ≤ m) :
    FindWithin m p e 16 (fun _ => True) := by
  intro ι hι L hL
  obtain ⟨V,hV,hv⟩ := free_kernel hp e L (n:=1) (by omega)
  have ha : ¬ Matches p (combine V (axis 0)) 0 := by
    intro hh
    have hh' := Matches.zero_iff.mp (hV _ hh) 0
    have : (p:ℤ) ∣ 1 := by simpa [axis] using hh'
    exact hp.not_dvd_one (by exact_mod_cast this)
  exact ⟨_,ha,Vanish.combine hv (axis 0),trivial⟩

end CY
end FourTerm
