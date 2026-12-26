module

public import FourTermBound.DVDNRootMean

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

open DT

variable {A : Chart p w U}

namespace Chart
variable (A : Chart p w U)

lemma prior_const (call : Call p C δ w t I f U) (r : ℝ) :
    (A.prior call).apply (fun _ => r) = r := by
  have he := (A.prior call).mul (fun _ => 1) r
  simpa only [mul_one,A.full call] using he

theorem fixed_site (call : Call p C δ w t I f U) {g : Pt I.n → ℝ}
    (hg : ∀ i ∈ I.sites, 0 ≤ g i) {z : Pt A.total} (hz : z ∈ A.box.sites) :
    avg I.sites (central p I g) ≤ (A.prior call).apply (fun u => g (A.place u z)) ∧
    (A.prior call).apply (fun u => g (A.place u z)) ≤ (1+overhead p I.n)*avg I.sites g := by
  rw [A.redraw_root call,← A.prior_const call (avg I.sites (central p I g)),
    ← A.prior_const call ((1+overhead p I.n)*avg I.sites g)]
  simp_rw [A.place_reset]
  constructor <;> apply Rule.mono <;> intro u hu
  · have hh := (A.supported call _).mp hu
    exact A.root_lower call hg ⟨u.1,u.2,hh.1,hh.2⟩ hz
  · have hh := (A.supported call _).mp hu
    exact A.root_upper call hg ⟨u.1,u.2,hh.1,hh.2⟩ hz

def baseMean (call : Call p C δ w t I f U) (g : Pt I.n → ℝ) :=
  (A.prior call).apply fun u => avg A.box.sites (g ∘ A.place u)

theorem base_bounds (call : Call p C δ w t I f U)
    {g : Pt I.n → ℝ} (hg : ∀ i ∈ I.sites, 0 ≤ g i) :
    avg I.sites (central p I g) ≤ A.baseMean call g ∧
    A.baseMean call g ≤ (1+overhead p I.n)*avg I.sites g := by
  unfold baseMean
  simp only [Function.comp_def]
  rw [Rule.avg_comm _ _ (fun z u => g (A.place u z))]
  refine ⟨?_,avg.bound (card_pos.mp A.box.card_pos) (fun z hz => (A.fixed_site call hg hz).2)⟩
  rw [← avg.const (card_pos.mp A.box.card_pos) (avg I.sites (central p I g))]
  exact avg.mono fun z hz => (A.fixed_site call hg hz).1

end Chart
end DN
end FourTerm
