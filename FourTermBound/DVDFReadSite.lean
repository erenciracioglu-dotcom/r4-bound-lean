module

public import FourTermBound.DVDFRequests

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

def sites (n : ℕ) (L : β → ℕ) (i : β) := uniform (cube n (L i))

def weight (V : Progressions n) (a : Pt n → ℝ) (x : Pt n) := a (V.point x)

omit [DecidableEq β] in
lemma site_full (h : System L) (n : ℕ) : ∀ i, Full (sites n L i) :=
  fun i => full (cube_nonempty n (h.pos i))

omit [DecidableEq β] in
lemma Encodes.valid (hp : Encodes L t w p) (h : System L) :
    ∀ i ∈ t, w i ∈ (sites n L i).atoms := by
  intro i hi
  rw [← hp _ hi]
  exact rems_mem (h.pos _) _

lemma fiber_eq (h : System L) (hp : Encodes L t w p) (V : Progressions n) :
    V.box.sites.filter (agrees (observation L) t w) =
      fiber V.box (period L t) p := by
  ext x
  rw [fiber,mem_filter,mem_filter]
  exact and_congr_right fun _ => h.recognize hp

lemma System.site_mean (h : System L) (hp : Encodes L t w p) (V : Progressions n)
    (a : Pt n → ℝ) :
    amount (sites n L) (uniform V.box.sites) (observation L) (weight V a) t w =
      mean V a (period L t) p *
        amount (sites n L) (uniform V.box.sites) (observation L) (fun _ => 1) t w := by
  rw [amount_mean (site_full h n) (hp.valid h),fiber_eq h hp]
  rfl

lemma pin_amount (hu : u ⊆ s \ t) (L : β → ℕ) (V : Progressions n)
    (a : Pt n → ℝ) (w y : β → Pt n) :
    amount (pin (sites n L) t w)
      (restricted (uniform V.box.sites) (sites n L) (observation L) t w)
      (observation L) a u y =
    amount (sites n L) (uniform V.box.sites) (observation L) a (t ∪ u) (both t w y) := by
  have he : cylinder (pin (sites n L) t w) (observation L) u y =
      cylinder (sites n L) (observation L) u y := by
    ext x
    exact prod_congr rfl fun i hi => by rw [pin,ite_eq_right (mem_sdiff.mp (hu hi)).2]
  rw [combined hu,exact_amount,exact_amount,he]


end DF.Residues
end FourTerm
