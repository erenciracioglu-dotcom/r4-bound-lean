module

public import FourTermBound.DVFactors

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
variable {d k q M : ℕ}

lemma Law.assoc (G : Law d k) (a b c : Vec d × Vec k) :
    G.prod (G.prod a b) c = G.prod a (G.prod b c) := by
  simp only [Law.prod,Prod.mk.injEq,add_assoc,true_and]
  ext r
  simp only [Pi.add_apply,Law.cross,mul_add,add_mul,sum_add_distrib]
  ring

namespace DQ

def frac (q : ℕ) (x : Pt d) : Vec d := fun r => (x r:ℝ)/q
def times (q : ℕ) (x : Pt d) : Pt d := fun r => q*x r

def pair (q : ℕ) (x : Pt d) (z : Pt k) := (frac q x,frac q z)

def intCross (G : Law d k) (x y : Pt d) : Pt k :=
  fun j => ∑ i, ∑ r, G.Ω j i r * x i * y r

lemma rational_cross (G : Law d k) (hq : 0 < q) (x y : Pt d) :
    G.cross (frac q x) (asReal (times q y)) = asReal (intCross G x y) := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  ext j
  simp only [Law.cross,frac,asReal,times,intCross,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp

lemma frac_change (hq : 0 < q) (hm : q^2 ∣ M) {x y : Pt d} (h : Matches M x y) :
    ∃ b : Pt d, frac q x = frac q y + asReal (times q b) := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  choose b hb using h.mod hm
  refine ⟨b,?_⟩
  funext r
  have he := congrArg (fun i : ℤ => (i:ℝ)) (hb r)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_pow,Int.cast_pow] at he
  simp only [frac,Pi.add_apply,asReal,times,Int.cast_mul,Int.cast_natCast]
  rw [sub_eq_iff_eq_add.mp he]
  field_simp
  ring

lemma pair_change (G : Law d k) (hq : 0 < q) (hm : q^2 ∣ M)
    {x y : Pt d} {z w : Pt k} (hx : Matches M x y) (hz : Matches M z w) :
    ∃ (b : Pt d) (c : Pt k),
      pair q x z = G.prod (pair q y w) (asReal b,asReal c) := by
  obtain ⟨b,hb⟩ := frac_change hq hm hx
  obtain ⟨c,hc⟩ := frac_change hq hm hz
  refine ⟨times q b,times q c - intCross G y b,?_⟩
  simp only [pair,Law.prod,hb,hc,rational_cross G hq,Prod.mk.injEq,true_and]
  ext r
  simp only [Pi.add_apply,asReal,Pi.sub_apply,Int.cast_sub]
  ring

def Response (F : Test d k) (a : Vec d × Vec k) (q : ℕ) (x : Pt d) (z : Pt k) :=
  F.F (F.G.prod a (pair q x z)).1 (F.G.prod a (pair q x z)).2

lemma response_mod (F : Test d k) (a : Vec d × Vec k)
    (hq : 0 < q) (hm : q^2 ∣ M) {x y : Pt d} {z w : Pt k}
    (hx : Matches M x y) (hz : Matches M z w) :
    Response F a q x z = Response F a q y w := by
  obtain ⟨b,c,h⟩ := pair_change F.G hq hm hx hz
  rw [Response,Response,h,← Law.assoc]
  exact F.invariant _ _ b c

end DQ
end FourTerm
