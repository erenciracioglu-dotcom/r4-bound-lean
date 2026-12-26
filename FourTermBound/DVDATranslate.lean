module

public import FourTermBound.DVDASeparate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable (K : Form G)

variable {g : G → ℂ}

lemma product (hd : Domain B D c) (a b g : G → ℂ) :
    twist K B a b c * moment K B g =
      ∑ p ∈ D, ∑ q ∈ D, sumForm B (first K B a g p q) (last K B b g p q) c *
        conj (K.F p q) := by
  rw [twist]
  simp only [sum_mul,sumForm]
  rw [← exchange]
  exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => pair_identity K hd hx hy a b g

lemma product_bound (hd : Domain B D c) (ha : UnitOn B a) (hb : UnitOn B b)
    (hg : UnitOn B g) (hc : Flat B c L) :
    ‖twist K B a b c‖ * ‖moment K B g‖ ≤ (D.card:ℝ)^2 * L := by
  rw [← norm_mul,product K hd]
  have hh (p q : G) :
      ‖sumForm B (first K B a g p q) (last K B b g p q) c * conj (K.F p q)‖ ≤ L := by
    rw [norm_mul,RCLike.norm_conj,K.norm,mul_one]
    exact hc _ _ (first_unit K ha hg p q) (last_unit K hd hb hg p q)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=D) fun p _ => (norm_sum_le _ _).trans
    (sum_le_sum (s:=D) fun q _ => hh p q)).trans
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

end DG.Skew
end FourTerm
