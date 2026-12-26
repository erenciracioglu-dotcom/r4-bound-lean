module

public import FourTermBound.DVDFPrimeBlock

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Mixing
variable {G Y : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup Y] [Fintype Y] {m p q : ℕ}

def advance (t : Fin m → Fin p) : Equiv.Perm (Family G m) where
  toFun y := (evaluate G t y,y.2)
  invFun y := (y.1-∑ i, (t i).val • y.2 i,y.2)
  left_inv := by intro y; simp [evaluate]
  right_inv := by intro y; simp [evaluate]

def along (q : ℕ) (f : G → ℝ) (y : Family G m) :=
  avg univ fun t : Fin m → Fin q => f (evaluate G t y)

omit [Fintype G] in
lemma reduce (h : ∀ b : G, q • b = 0) (n : ℕ) (b : G) : (n % q) • b = n • b := by
  have ht := congrArg (fun u : ℕ => u • b) (Nat.mod_add_div' n q)
  simpa only [add_smul,mul_smul,h,smul_zero,add_zero] using ht

variable [NeZero q]

omit [Fintype G] in
lemma add_step (h : ∀ b : G, q • b = 0) (y : Family G m)
    (s : Fin m → Fin q) (t : Fin m → Fin p) :
    evaluate G s (advance t y) = evaluate G (s + fun i => Fin.ofNat q (t i).val) y := by
  simp only [evaluate,advance,Equiv.coe_fn_mk,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Pi.add_apply,Fin.val_add,Fin.val_ofNat,reduce h,add_smul,sum_add_distrib]
  abel

omit [Fintype G] in
lemma invariant (h : ∀ b : G, q • b = 0) (f : G → ℝ)
    (y : Family G m) (t : Fin m → Fin p) : along q f (advance t y) = along q f y := by
  simp only [along,add_step h]
  exact shifted _ (fun s => f (evaluate G s y))

lemma move_pair (h : ∀ b : G, q • b = 0) (f g : G → ℝ) (t : Fin m → Fin p) :
    avg univ (fun y => along q f y * g (evaluate G t y)) =
      avg univ (fun y : Family G m => along q f y * g y.1) := by
  rw [avg,avg]
  congr 1
  refine Fintype.sum_equiv (advance t) _ _ ?_
  intro y
  rw [invariant h]
  rfl

end DF.Mixing
end FourTerm
