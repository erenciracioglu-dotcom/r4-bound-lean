module

public import FourTermBound.DVDAAvoid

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

/-- A real linear coordinate separated from multiples of q on a finite set. -/
def Safe (q : ℕ) (T : Finset G) (f : G →+ ℝ) :=
  ∀ z ∈ T, ∀ j : ℤ, |f z - q*j| < 1 → z = 0

def reduce (p q : ℕ) (a : ZMod p) (L : G →+ ℤ) : G →+ ℝ where
  toFun z := (q:ℝ)/p * (a.val * (L z:ℝ))
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

lemma safe_reduction (hq : 0 < q) (hp : 0 < p) {a : ZMod p}
    (ha : ∀ z ∈ T, z ≠ 0 → a*(L z:ZMod p) ∉ band p q) :
    Safe q T (reduce p q a L) := by
  let : NeZero p := ⟨hp.ne'⟩
  intro z hz j hj
  by_contra hn
  apply ha _ hz hn
  let v : ℤ := a.val*L z - p*j
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have he : reduce p q a L z - q*j = (v:ℝ)*q/p := by
    change (q:ℝ)/p * (a.val * (L z:ℝ)) - _ = _
    unfold v
    push_cast
    field_simp
  rw [he,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,div_lt_iff₀ hp',one_mul] at hj
  have hh := small_band hq hj
  simpa only [v,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,sub_zero] using hh

theorem choose_safe (h : Separates G) (hq : q = 16*T.card) (ht : T.Nonempty) :
    ∃ f, Safe q T f := by
  obtain ⟨L,hL⟩ := detect h T
  obtain ⟨p,hp,hq',hl⟩ := modulus hL q
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨a,ha⟩ := avoids hq hq' hl
  have hh : 0 < q := hq ▸ Nat.mul_pos (by decide) (card_pos.mpr ht)
  exact ⟨_,safe_reduction hh hp.pos ha⟩

end DA.Model
end FourTerm
