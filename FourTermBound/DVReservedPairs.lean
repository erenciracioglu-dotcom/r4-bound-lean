module

public import FourTermBound.DVDNProducts
public import FourTermBound.DVFreeBlock

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN.Products
variable {p a : ℕ}
attribute [local irreducible] K E B P T rank

def Clear (D : Products p a (DS.rest p a)) :=
  ∀ i k, freeCols p ≤ (D.row i k).val ∧ freeCols p ≤ (D.col i k).val

def reserved (p a : ℕ) (r : Fin 2) (i : Fin a) (k : Fin (realPairs p)) : Fin (DS.rest p a) :=
  Fin.natAdd (freeCols p) (finProdFinEquiv (finProdFinEquiv (r,i),k))

lemma reserved_inj {r r' : Fin 2} {i i' : Fin a} {k k' : Fin (realPairs p)}
    (h : reserved p a r i k = reserved p a r' i' k') :
    r = r' ∧ i = i' ∧ k = k' := by
  have he := congrArg Fin.val h
  simp only [reserved,Fin.val_natAdd,Nat.add_right_inj] at he
  have hp := finProdFinEquiv.injective (Fin.ext he)
  rw [Prod.mk.injEq,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq] at hp
  exact ⟨hp.1.1,hp.1.2,hp.2⟩

def fixed (p a : ℕ) : Products p a (DS.rest p a) where
  row := reserved p a 0
  col := reserved p a 1
  rows _ _ _ _ h := (reserved_inj h).2
  cols _ _ _ _ h := (reserved_inj h).2
  disjoint _ _ _ _ h := zero_ne_one (reserved_inj h).1
  c _ := 0
  coeff _ _ := exp (-(B p))
  small _ := by rw [abs_zero]; positivity
  bump _ _ := by rw [sub_self,abs_zero]; positivity

theorem fixed_clear (p a : ℕ) : (fixed p a).Clear := by
  intro i k
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

end DN.Products
end FourTerm
