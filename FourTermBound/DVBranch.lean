module

public import FourTermBound.DVModSystem
public import FourTermBound.DVRational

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

lemma response_test (F : Test d k) (b : Vec d × Vec k)
    (hq : 0 < q) (hm : q^2 ∣ m) : TestMod m (Response F b q) := by
  refine ⟨fun x z => ?_,fun _ _ _ _ => response_mod _ _ hq hm⟩
  unfold Response
  rw [abs_of_nonneg (F.cap _ _).1]
  exact (F.cap _ _).2

lemma match_rems (q : ℕ) (x : Pt d) : Matches q (rems q x) x := by
  rw [matches_iff]
  funext i
  simp [rems]

lemma match_same (q : ℕ) (x : Pt d) : Matches q x x :=
  (matches_iff _ _ _).mpr rfl

namespace Branch
variable (R : Branch D)

lemma agree_congr {i i' : Pt j} {b b' : Pt a} {u u' : Pt s} {v v' : Pt n}
    (hi : Matches (D.h*R.g) i i') (hb : Matches (D.h*R.g) b b')
    (hu : Matches (D.h*R.g) u u') (hv : Matches (D.h*R.g) v v') :
    R.agree i b u v ↔ R.agree i' b' u' v' := by
  have hh := dvd_mul_right D.h R.g
  have hg := dvd_mul_left R.g D.h
  have hs : Matches D.h (D.site D.base u v) (D.site D.base u' v') :=
    fun l => (D.L l).mod_eval (args_mod (match_same _ _) (hu.mod hh) (hv.mod hh))
  have hr : Matches R.g (R.sub i u v) (R.sub i' u' v') :=
    fun l => (R.L l).mod_eval (args_mod (hi.mod hg) (hu.mod hg) (hv.mod hg))
  have hp : Matches R.g (D.output (R.sub i u v) u v) (D.output (R.sub i' u' v') u' v') :=
    fun l => (D.P l).mod_eval (args_mod hr (hu.mod hg) (hv.mod hg))
  simp only [agree,matches_iff]
  rw [(matches_iff _ _ _).mp (hi.mod hh),(matches_iff _ _ _).mp hs,
    (matches_iff _ _ _).mp hp,(matches_iff _ _ _).mp (hb.mod hg)]

lemma sub_affine (u : Pt s) (l : Fin D.m) :
    SplitAffine (fun i v => (R.sub i u v l:ℝ)) :=
  (R.L l).split (args_split (z:=fun i (_ : Pt n) => i)
    (fun r => SplitAffine.left (Affine.coord r)) u)

lemma output_mixed (u : Pt s) (l : Fin a) :
    Mixed fun i v => (D.output (R.sub i u v) u v l:ℝ) :=
  (D.P l).mixed (args_split (z:=fun i v => R.sub i u v) (R.sub_affine u) u)

theorem right_joint (q : ℕ) (u : Pt s) :
    ∃ G : Joint j n d k, ∀ i v, G.point i v =
      pair q (D.horiz (R.sub i u v) u v) (D.central (R.sub i u v) u v) := by
  have h := args_split (z:=fun i v => R.sub i u v) (R.sub_affine u) u
  apply SplitAffine.joint
  · intro r
    simpa only [frac,System.horiz,div_eq_inv_mul] using ((D.X r).split h).scale (q:ℝ)⁻¹
  · intro r
    simpa only [frac,System.central,div_eq_inv_mul] using ((D.Z r).mixed h).scale (q:ℝ)⁻¹

def right (q : ℕ) (u : Pt s) := (R.right_joint q u).choose

lemma right_eval (q : ℕ) (u : Pt s) (i : Pt j) (v : Pt n) :
    (R.right q u).point i v =
      pair q (D.horiz (R.sub i u v) u v) (D.central (R.sub i u v) u v) :=
  (R.right_joint q u).choose_spec i v

def coeff (q : ℕ) : Fin k → Vec a := fun r l => (R.A r l:ℝ) / q

lemma pair_linear (q : ℕ) (x : Pt d) (z : Pt k) (b : Pt a) :
    pair q x (z + linear R.A b) = DT.move (pair q x z) (action (R.coeff q) b) := by
  refine Prod.ext rfl ?_
  ext r
  simp only [pair,DT.move,frac,Pi.add_apply,linear,Int.cast_add,Int.cast_sum,Int.cast_mul,
    action,coeff,add_mul,div_eq_mul_inv,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Branch
end DQ
end FourTerm
