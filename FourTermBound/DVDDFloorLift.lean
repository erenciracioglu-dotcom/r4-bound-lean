module

public import FourTermBound.DVDDIntLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

namespace Binary
variable {s : ℝ} {t : Pt m} {p : Pt d}

def round_down (A : Line m d) (x : Pt m) : Pt (m+d) :=
  Fin.append x (fun j => ⌊A x j⌋)

lemma injective (A : Line m d) : Function.Injective (round_down A) := by
  intro x y he
  ext i
  simpa only [round_down,Fin.append_left] using congrFun he (Fin.castAdd d i)

lemma diameter (J : Box) (X : Line J.n d) :
    Diameter (fits J X) (J.sites.image (round_down X)) 2 := by
  intro x hx y hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  have he : round_down X t - round_down X u =
      Fin.append (t-u) (fun j => ⌊X t j⌋-⌊X u j⌋) := by
    ext i
    cases i using Fin.addCases <;> simp [round_down]
  rw [he,fits_append]
  constructor
  · intro i
    obtain ⟨ha,hb⟩ := (J.mem _).mp ht i
    obtain ⟨hc,hd⟩ := (J.mem _).mp hu i
    rw [Pi.sub_apply]
    exact_mod_cast (show |t i-u i| ≤ 2*(J.H i:ℤ) by rw [abs_le]; omega)
  intro i
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,asReal,Int.cast_sub,abs_le]
  constructor <;> linarith only [Int.floor_le (X t i),Int.lt_floor_add_one (X t i),
    Int.floor_le (X u i),Int.lt_floor_add_one (X u i)]

end Binary

end DD
end FourTerm
