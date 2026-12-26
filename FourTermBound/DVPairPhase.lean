module

public import FourTermBound.DVPairGate
public import FourTermBound.DVProductMatrix

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}

variable {ν : Pos j → ℝ} {s t' : Finset (Col j)}

def phase (ν : Pos j → ℝ) (x y : Col j) : ℝ :=
  ∑ i, ν i * productCol x y i

def kernel (ν : Pos j → ℝ) (f g : Col j → ℂ) (x y : Col j) :=
  f x * (g y * wave (phase ν x y))

def bilinear (s t : Finset (Col j)) (ν : Pos j → ℝ) (f g : Col j → ℂ) :=
  cavg s (fun x => cavg t (fun y => kernel ν f g x y))

lemma shift_gate (hs : s.Nonempty) (ht : t'.Nonempty) (hi : s ⊆ pool j L)
    (hi' : t' ⊆ pool j L) (f g : Col j → ℂ) :
    bilinear s t' ν f g = ((pool j L).card:ℂ)/s.card * (((pool j L).card:ℂ)/t'.card *
      bilinear (pool j L) (pool j L) ν (gate s f) (gate t' g)) := by
  have hh (x : Col j) := gated ht hi' g (fun y => wave (phase ν x y))
  simp only [bilinear,kernel,cavg.mul,hh]
  have he := gated hs hi f
    (fun x => ((pool j L).card:ℂ)/t'.card *
      cavg (pool j L) (fun y => gate t' g y * wave (phase ν x y)))
  rw [he]
  congr 1
  rw [← cavg.mul]
  exact cavg.congr fun _ _ => mul_left_comm _ _ _

lemma lift_gate (hs : s.Nonempty) (ht : t'.Nonempty) (hi : s ⊆ pool j L)
    (hi' : t' ⊆ pool j L) (p : ((pool j L).card:ℝ) ≤ exp (8*a)*s.card)
    (p' : ((pool j L).card:ℝ) ≤ exp (8*a)*t'.card) {f g : Col j → ℂ}
    (h : exp (-b) ≤ ‖bilinear s t' ν f g‖) :
    exp (-(16*a+b)) ≤
      ‖bilinear (pool j L) (pool j L) ν (gate s f) (gate t' g)‖ := by
  rw [shift_gate hs ht hi hi',norm_mul,norm_mul] at h
  have hu := h.trans (mul_le_mul (reweight p)
    (mul_le_mul_of_nonneg_right (reweight p') (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (exp_pos _).le)
  rw [← mul_assoc,← exp_add] at hu
  rw [show -(16*a+b) = -b-(8*a+8*a) by ring,exp_sub,div_le_iff₀' (exp_pos _)]
  exact hu

def probe : Pos j → Var j × Var j
  | .inl none => (none,none)
  | .inl (some i) => (none,some i)
  | .inr p => (some p.val.1,some p.val.2)

lemma col_probe (i : Pos j) :
    productCol (unitAt (probe i).1) (unitAt (probe i).2) = unitAt i := by
  rcases pos_cases i with rfl|⟨k,rfl⟩
  · funext s
    change gather _ s = _
    rcases s with (_|l)|h <;> simp [Cubes.Count.root,probe,gather,unitAt,tensor]
  cases k with
  | inl i => exact product_basis (.inl i)
  | inr p => exact product_basis (.inr p)

lemma phase_probe (ν : Pos j → ℝ) (i : Pos j) :
    phase ν (unitAt (probe i).1) (unitAt (probe i).2) = ν i := by
  simp [phase,col_probe,unitAt,mul_ite]

end Series
end Cubes
end FourTerm
