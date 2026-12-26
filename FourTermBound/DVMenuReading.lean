module

public import FourTermBound.DVMenuKeys
public import FourTermBound.DVMenuPrices

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

namespace Menu
variable {x r H y : ℝ} {M : ℕ}


open DQ
variable {q k : ℕ}


variable {F : Test d k} {g g' : Vec d × Vec k}
  {u u' : Pt d} {v v' : Pt k}

lemma snapped {w w' : Vec d} (hm : Bounded (w'-w) (exp (-(20*H)))) :
    Bounded (w' - point H (snap H w)) (2*exp (-(20*H))) := by
  intro i
  have hi := abs_le.mp (snap_error H w i)
  have hh := abs_le.mp (hm i)
  simp only [Pi.sub_apply,abs_le] at hi hh ⊢
  constructor <;> linarith only [hi.1,hi.2,hh.1,hh.2]

theorem accuracy (h : Budget x H b) (hf : Data F x)
    (hg : Bounded g'.1 (exp H))
    (hx : Bounded (g'.1-g.1) (exp (-(20*H)))) (hz : Bounded (g'.2-g.2) (exp (-(20*H))))
    (hq : 0 < q) (hu : Matches (q^2) u' u) (hv : Matches (q^2) v' v) (m : Vec d × Vec k) :
    |Response F (F.G.prod g' m) q u' v' - read F H (encode H g q u v) m|
      ≤ DI.threshold x/16 := by
  unfold read encode
  simp only
  rw [response_mod F _ hq (dvd_refl (q^2)) (hu.trans (match_rems _ _).symm)
    (hv.trans (match_rems _ _).symm)]
  let r := pair q (rems (q^2) u) (rems (q^2) v)
  let l := (point H (snap H g.1),point H (snap H g.2))
  change |F.read (F.G.prod (F.G.prod g' m) r) -
    F.read (F.G.prod (F.G.prod l m) r)| ≤ _
  rw [Law.assoc,Law.assoc]
  exact (hf.left g' l (F.G.prod m r) (exp_pos _).le hg (by positivity : 0 ≤ 2*exp (-(20*H)))
    (snapped hx) (snapped hz)).trans h.tolerance

end Menu
end DN
end FourTerm
