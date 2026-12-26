module

public import FourTermBound.DVDNExpose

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

variable {A : Chart p w U}

variable {q : ℕ}

lemma escapes {d c h : ℝ} {v : ℤ} (hv : 0 ≤ v) (hq : v ≤ q) :
    ((lattice d c h).filter (fun z => z+v ∉ lattice d c h)).card ≤ q := by
  let b := ⌊(c+h)/d⌋
  have hh : (lattice d c h).filter (fun z => z+v ∉ lattice d c h) ⊆ Ioc (b-q) b := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := mem_Icc.mp hz
    change z ≤ b at hu
    refine mem_Ioc.mpr ⟨?_,hu⟩
    by_contra! h
    apply he
    exact mem_Icc.mpr ⟨by omega,show z+v ≤ b by omega⟩
  apply (card_le_card hh).trans
  rw [Int.card_Ioc]
  omega

namespace Chart
variable (A : Chart p w U)

def trans (v : Seed A) (u : Inputs A) : Inputs A := (u.1+v,u.2)

lemma trans_inj (v : Seed A) : Function.Injective (A.trans v) := by
  intro u u' h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h₁) h₂

def leaves (v : Seed A) (i : Fin I.n) (j : Option (Fin A.total)) (u : Inputs A) :=
  (u.1 i j + v i j) ∉ A.choices true i j

lemma one_escape (call : Call p C δ w t I f U) (v : Seed A)
    (i : Fin I.n) (j : Option (Fin A.total)) (hv : 0 ≤ v i j) (hq : v i j ≤ q) :
    (A.prior call).prob (A.leaves v i j) ≤ (q:ℝ)/exp (P p^12) := by
  rw [Rule.prob,A.expose call i j]
  apply (A.prior call).cap (by positivity)
  intro u _
  simp only [leaves,replace,avg.reset,Function.update_self]
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg q) (exp_pos _)
    (A.count_big call true i j))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (escapes hv hq)

end Chart
end DN
end FourTerm
