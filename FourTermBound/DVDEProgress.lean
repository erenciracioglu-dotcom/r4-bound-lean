module

public import FourTermBound.DVDEAgain

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

open DH Control DJ
variable {F : Test d k} {g : Orbit I.n d k} {j : Pt k} {T : Vec d → ℂ}
  {S : DK.Frame k} {U : Forms I.n}

variable {e : ℕ}

variable (h : Setting I b) (C : Position I b F g D o e)
include h C

lemma Position.progress (hf : Data F b) (hd : 0 < D) (hq : 0 < q)
    (hr : (q:ℝ) ≤ exp (b^6)) (he : ((D*q:ℕ):ℝ) ≤ exp (b^34))
    (hv : Child I D o q V) (hw : Child I D o q W)
    (hm : 10*exp (-(b^4)) ≤ gap V W (fun x => (g.test F x:ℂ))) (hp : Matches D p o) :
    Nonempty (Position I b F g (D*q) p (e+1)) := by
  have hb := large h.base
  obtain ⟨E⟩ := Fejer.vertical (C:=100) (by decide) d k F b (by exact_mod_cast hb) hf
  obtain ⟨j,hj,hh⟩ := select_mode E hb hm
  have ht := E.modes j hj
  by_cases hu : Known C.S j
  · exact C.again h hu ht hv hw he hh hp
  exact C.new_row h hf hu ht (h.mode hf ht hv hw hd hq hr he hh) hp

end Branch

end DE
end FourTerm
