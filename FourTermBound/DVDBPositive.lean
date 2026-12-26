module

public import FourTermBound.DVDBFloor
public import FourTermBound.DVCZInstance
public import FourTermBound.DVDCPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
open DC
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

def shiftSum (F W : G → ℝ) (h : G) := av fun x => F x * W (x+h)
def excess (F W : G → ℝ) := av fun h => max 0 (shiftSum F W h)

lemma shifted (F W : G → ℝ) (y : G) :
    shiftSum F W (-y) = av (fun x => F (x+y)*W x) := by
  rw [shiftSum,← av_map (Equiv.addRight y).bijective]
  simp only [Equiv.coe_addRight,add_neg_cancel_right]

lemma selected (F W : G → ℝ) (v : ℝ) :
    ∃ Y : G → ℝ, Capped Y 1 ∧ exp (-v)*excess F W =
      av (fun y => av (fun x => exp (-v)*W x * Y y * F (x+y))) := by
  let Y := fun y => ShiftRoth.flag (0 ≤ shiftSum F W (-y))
  refine ⟨Y,⟨fun x => flag_nn _,fun x => flag_le _⟩,?_⟩
  rw [excess,← av_map (Equiv.neg G).bijective,← av_mul]
  apply av_congr
  intro y
  change exp (-v)*max 0 (shiftSum F W (-y)) = _
  have he : max 0 (shiftSum F W (-y)) = Y y * shiftSum F W (-y) := by
    unfold Y
    by_cases h : 0 ≤ shiftSum F W (-y)
    · rw [flag_one h,one_mul,max_eq_right h]
    rw [flag_zero h,zero_mul,max_eq_left (le_of_not_ge h)]
  rw [he,shifted,← av_mul,← av_mul]
  exact av_congr fun _ => by ring

lemma positive_part (S : Scheme) (hf : Capped f (exp S.v))
    (hc : DC.Compared S.p 0 (4*exp (-S.p)) (signed f g 1)) (hg : Capped g 2)
    (hx : Capped X (exp S.v)) :
    excess (signed f g (1+100*S.t)) X ≤ exp (-S.v) := by
  obtain ⟨Y,hy,he⟩ := selected (signed f g (1+100*S.t)) X S.v
  have hs : Capped (fun x => exp (-S.v)*X x) 1 := DC.shrink hx
  apply le_of_mul_le_mul_left _ (exp_pos (-S.v))
  rw [he,← exp_add,show -S.v + -S.v = -2*S.v by ring]
  exact variable_cut S hf hc hg hs hy

lemma excess_le (h : ∀ x, f x ≤ g x) (hx : ∀ x, 0 ≤ X x) :
    excess f X ≤ excess g X := by
  apply av_mono
  intro y
  exact max_le_max le_rfl (av_mono fun x => mul_le_mul_of_nonneg_right (h _) (hx _))

lemma shift_price (ht : 0 < t) (ht' : t ≤ 1/100)
    (ha : 10^8*(CZ.factor (2*copiesCount t))^5 ≤ a) (hv : 1 ≤ v)
    (hf : Capped f (exp v)) (hg : Capped g 2)
    (hc : DC.Compared (DC.price a v) 0 (4*exp (-DC.price a v)) (signed f g 1))
    (hx : Capped X (exp v)) : excess (signed f g (1+100*t)) X ≤ exp (-v) := by
  let m := 2*copiesCount t
  have h : Batch t v (CZ.factor m*v) m (copiesCount t) :=
    ⟨ht,ht',hv,rfl,rfl,rfl⟩
  have hp : 4*toll (CZ.factor m*v) (√(CZ.factor m*v)) ≤ DC.price a v := h.fee_ceiling ha
  exact positive_part (f:=f) (g:=g) (X:=X) (h.instanceOf hp) hf hc hg hx
end DB
end FourTerm
