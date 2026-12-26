module

public import FourTermBound.DVCRT
public import FourTermBound.DVSection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k m q : ℕ} {D : System j s n a d k}

lemma permute_avg (hq : 0 < q) {f : Pt m → ℝ} (hf : Cyclic q f)
    (P : Pt m → Pt m) (hP : ∀ x y, Matches q (P x) (P y) → Matches q x y) :
    avg (cube m q) f = avg (cube m q) (fun x => f (P x)) := by
  let φ (x : Pt m) := rems q (P x)
  have hφ : Set.InjOn φ (cube m q) := by
    intro x hx y hy he
    exact cube_unique hx hy (hP _ _ ((matches_iff _ _ _).mpr he))
  have hh : (cube m q).image φ = cube m q :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => rems_mem hq _)
      (card_image_of_injOn hφ).ge
  apply Eq.trans _ (avg.congr (f:=fun x => f (φ x)) (fun x _ => hf _ _ (match_rems _ _)))
  rw [avg,avg,← sum_image hφ,hh]

namespace Inverse
variable (W : Inverse D)

lemma param_match {x y : Pt D.m} (h : Matches q x y) (i : Pt j) (u : Pt s) (v : Pt n) :
    Matches q (W.param i u v x) (W.param i u v y) := by
  have ht : Matches q (D.base + times D.h x) (D.base + times D.h y) :=
    (Matches.same _ _).add (h.mul.mod (dvd_mul_left _ _))
  have he : Matches q (D.site (D.base+times D.h x) u v) (D.site (D.base+times D.h y) u v) :=
    fun l => (D.L l).mod_eval (args_mod ht (Matches.same _ _) (Matches.same _ _))
  exact ht.add (((Matches.same _ _).sub he).linear W.T)

lemma out_match {x y : Pt D.m} (h : Matches q x y) (i : Pt j) (u : Pt s) (v : Pt n) :
    Matches q (W.out i u v x) (W.out i u v y) :=
  fun l => (D.P l).mod_eval (args_mod (W.param_match h i u v) (Matches.same _ _) (Matches.same _ _))

lemma first_match {x y : Pt D.m} (h : Matches q x y) (i : Pt j) (u : Pt s) (v : Pt n) :
    Matches q (W.first i u v x) (W.first i u v y) :=
  fun l => (D.X l).mod_eval (args_mod (W.param_match h i u v) (Matches.same _ _) (Matches.same _ _))

lemma last_match {x y : Pt D.m} (h : Matches q x y) (i : Pt j) (u : Pt s) (v : Pt n) :
    Matches q (W.last i u v x) (W.last i u v y) :=
  fun l => (D.Z l).mod_eval (args_mod (W.param_match h i u v) (Matches.same _ _) (Matches.same _ _))
end Inverse

/-- A permutation implementing the output translation, with charge unchanged.
This is a finite version of uniformity within the derivative cosets of CY. -/
structure Plan (W : Inverse D) (q : ℕ) where
  g : Pt D.m → ℕ
  A : Fin k → Pt a
  pos : ∀ t, 0 < g t
  divides : ∀ t, g t ∣ q
  periodic : ∀ x y, Matches q x y → g x = g y
  move : ∀ (i : Pt j) (u : Pt s) (v : Pt n) (y : Pt a), ∃ f : Pt D.m → Pt D.m,
    (∀ t, g (f t) = g t) ∧ (∀ t z, Matches q (f t) (f z) → Matches q t z) ∧
    ∀ t, Matches q (W.out i u v (f t)) (W.out i u v t + times (g t) y) ∧
      Matches q (W.first i u v (f t)) (W.first i u v t) ∧
      Matches q (W.last i u v (f t)) (W.last i u v t + linear A (times (g t) y))

namespace Plan
variable {W : Inverse D}

def weight (P : Plan W q) := avg (cube D.m q) (fun t => (P.g t:ℝ)^(a+1))

lemma weight_nonneg (P : Plan W q) : 0 ≤ P.weight :=
  avg.nonneg fun _ _ => by positivity

def transport (P : Plan W D.M) (x : ℝ)
    (h : (D.h:ℝ)^j * P.weight ≤ exp (x^150)) : Transport W x where
  g := P.g
  A := P.A
  pos := P.pos
  divides := P.divides
  moment := by simpa only [weight,pow_succ,← mul_assoc,← avg.mul] using h
  shift := by
    intro i u v y φ hφ
    obtain ⟨f,_,hin,he⟩ := P.move i u v y
    let F (t : Pt D.m) := φ (W.out i u v t) (W.first i u v t) (W.last i u v t)
    have hf : Cyclic D.M F := fun _ _ h' => hφ _ _ _ _ _ _
      (W.out_match h' _ _ _) (W.first_match h' _ _ _) (W.last_match h' _ _ _)
    apply (permute_avg D.positive hf f hin).trans
    exact avg.congr fun t _ => hφ _ _ _ _ _ _ (he t).1 (he t).2.1 (he t).2.2

end Plan
end DQ
end FourTerm
