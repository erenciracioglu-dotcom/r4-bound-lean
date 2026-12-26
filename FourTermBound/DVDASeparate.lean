module

public import FourTermBound.DVDATag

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

def first (B : Finset G) (a g : G → ℂ) (p q x : G) :=
  a x * tag B (fun u => u-x) g p * conj (K.F x q)

def last (B : Finset G) (b g : G → ℂ) (p q y : G) :=
  b y * tag B (fun v => v+v-y) (fun v => conj (g v)) q * conj (K.F p y)

lemma first_unit (ha : UnitOn B a) (hg : UnitOn B g) (p q : G) :
    UnitOn B (first K B a g p q) := by
  intro x hx
  rw [first,norm_mul,norm_mul,RCLike.norm_conj,K.norm,mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (tag_cap (fun _ _ _ _ => sub_left_inj.mp) hg p)).trans (ha x hx)

lemma last_unit (hd : Domain B D c) (hb : UnitOn B b) (hg : UnitOn B g) (p q : G) :
    UnitOn B (last K B b g p q) := by
  intro y hy
  rw [last,norm_mul,norm_mul,RCLike.norm_conj,K.norm,mul_one]
  have hc : UnitOn B (fun v => conj (g v)) := by
    intro v hv
    simp only [RCLike.norm_conj]
    exact hg v hv
  apply le_trans _ (hb y hy)
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact tag_cap (fun u hu v hv he => hd.unique u hu v hv (sub_left_inj.mp he)) hc q

lemma pair_identity (hd : Domain B D c) (hx : x ∈ B) (hy : y ∈ B) (a b g : G → ℂ) :
    (a x*b y*c (x+y)*K.F x y)*moment K B g =
      ∑ p ∈ D, ∑ q ∈ D, (first K B a g p q x * last K B b g p q y * c (x+y)) *
        conj (K.F p q) := by
  rw [← shifted hd K hx hy]
  simp only [mul_sum,first,last]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  let m := a x*b y*c (x+y)*tag B (fun u => u-x) g p *
    tag B (fun v => v+v-y) (fun v => conj (g v)) q
  calc
    _ = m*(K.F x y * conj (K.F (x+p) (y+q))) := by unfold m; ring
    _ = _ := by rw [K.transport]; unfold m; ring

omit [AddCommGroup G] in
lemma exchange (B D : Finset G) (u : G → G → G → G → ℂ) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ p ∈ D, ∑ q ∈ D, u x y p q =
    ∑ p ∈ D, ∑ q ∈ D, ∑ x ∈ B, ∑ y ∈ B, u x y p q := by
  have hh := sum_comm (s:=B ×ˢ B) (t:=D ×ˢ D)
    (f:=fun (x : G × G) (p : G × G) => u x.1 x.2 p.1 p.2)
  simpa only [sum_product] using hh

end DG.Skew
end FourTerm
