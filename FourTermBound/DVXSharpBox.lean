module

public import FourTermBound.DVDATheorem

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

variable [DecidableEq G] {b : ℝ} {f : G →+ ℝ} {j k : ℤ}

attribute [local irreducible] npowRec
set_option exponentiation.threshold 4096
open ShiftRoth Price

/-- The integer box of the small doubling step, with the rank and the size
loss before they are rounded to powers of `b`. The box is the one of
`integer_box`. -/
theorem integer_box_sharp {S : Finset (DG.Model.PairInt n)}
    (hb : 10^600 ≤ b) (hs : S.Nonempty)
    (hl : ((S+S).card:ℝ) ≤ exp (33000*b^40)*S.card) :
    ∃ (d : ℕ) (V R : Matrix (Fin d) (Fin n) ℤ) (M : Fin d → ℕ),
      DG.Model.InFour S b V R M ∧ (d:ℝ) ≤ 10^525*(level b)^3 + 1 ∧
      (S.card:ℝ) ≤ exp (10^540*(level b)^4*log (a b) + b^123)*
        (DG.Progression.box M 1).card := by
  let : NeZero (order S) := ⟨(order_pos hs).ne'⟩
  obtain ⟨f,X,hx⟩ := copy (separated n) hs
  obtain ⟨Γ,w,hw,hr,ht,he⟩ := density (level_ok hb) (wide hb) (hx.dense hs rfl hb hl)
  obtain ⟨m,M,σ,hm,hp,hi,hu,hc⟩ := Lattice.cyclic hw
  have hh := rank_price hb (n:=Γ.card) hr
  have hy : (m:ℝ) ≤ ((Γ.card+1:ℕ):ℝ) := by exact_mod_cast hm
  have hs' : (S.card:ℝ) ≤ size (univ : Finset (ZMod (order S))) := by
    rw [size,card_univ,ZMod.card]
    exact_mod_cast order_ge hs
  obtain ⟨g,hg,hj,hk⟩ := hx.localize hi (fun x h => he _ (hu x h))
  obtain ⟨V,R,hV⟩ := rows hg hp
  have h1 := hs'.trans ht.le_exp
  have h2 := hc.trans (mul_le_mul_of_nonneg_right (box_price hb hh) (Nat.cast_nonneg _))
  refine ⟨m,V,R,M,⟨hy.trans (hh.trans (pow_le_pow_right₀ (one hb) (by decide))),hp,?_,
    fun v hv => by rw [hV v hv]; exact hk v hv,total_price hb hh h1 hc⟩,?_,?_⟩
  · intro v hv w hw' eq
    rw [hV v hv,hV w hw'] at eq
    exact hj hv hw' eq
  · have hr' : (Γ.card:ℝ) ≤ 10^525*(level b)^3 := hr
    apply hy.trans
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hr']
  · exact (h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)).trans_eq
      (by rw [exp_add]; ring)

end DA.Model
end FourTerm
