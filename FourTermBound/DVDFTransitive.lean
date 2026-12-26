module

public import FourTermBound.DVDFMoveProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {β Ω : Type} [DecidableEq β] {μ : β → Measure Ω} {ν : Measure Ω}
  {s : Finset β} {f : (β → Ω) → ℝ} {v w : β → Ω} {k : ℕ} {ε L : ℝ}

variable [AddCommGroup Ω] {X : Ω → β → Ω}


def Near (ν : Measure Ω) (y : Ω) (ε : ℝ) :=
  ∀ g : Ω → ℝ, ∀ M : ℝ, (∀ x, |g x| ≤ M) →
    |mass ν g - mass ν (fun x => g (x+y))| ≤ ε*M

def orbitMap (X : Ω → β → Ω) (x : Ω) (i : β) (y : Ω) := X (x+y) i

variable [Fintype β]

lemma average_orbit (hn : Normal μ) (hf : LocalTo s f) (hv : Full ν)
    (hh : ∀ x i, ∀ g : Ω → ℝ, mass (μ i) (fun a => g (orbitMap X x i a)) = mass (μ i) g)
    (z : β → Ω) :
    total μ s (fun w => mass ν (fun x => f (applyEach (orbitMap X x) w))) z =
      total μ univ f z := by
  rw [total_mass _ _ ν (fun x w => f (applyEach (orbitMap X x) w))]
  simp only [shifted_local hn hf _ (hh _),mass,← sum_mul,hv.unit,one_mul]

omit [AddCommGroup Ω] [Fintype β] in
lemma compare_total (hn : Normal μ) (s : Finset β) {g : (β → Ω) → ℝ} {C M : ℝ}
    (hg : ∀ w, (∀ i ∈ s, w i ∈ (μ i).atoms) → |C-g w| ≤ M) (z : β → Ω) :
    |C - total μ s g z| ≤ M := by
  have he := (abs_total μ s (fun w => C-g w) z).trans (on_atoms μ s hg z)
  rw [tot_sub,constant hn,constant hn] at he
  exact he

theorem orbit_close (hn : Normal μ) (hv : Full ν)
    (hx : ∀ x y i, X (x + X y i) i = X (x+y) i)
    (hh : ∀ x i, ∀ g : Ω → ℝ, mass (μ i) (fun a => g (orbitMap X x i a)) = mass (μ i) g)
    (hl : ∀ s : Finset β, s.card ≤ k → ∀ w : β → Ω, (∀ i ∈ s, w i ∈ (μ i).atoms) →
      ∃ y, Near ν y ε ∧ ∀ i ∈ s, X y i = w i) :
    Close μ ν X k ε := by
  intro s hs f hf M hm z
  rw [← average_orbit hn hf hv hh z]
  apply compare_total hn
  intro w hw
  obtain ⟨y,hy,he⟩ := hl s hs w hw
  have hi x : f (applyEach (orbitMap X x) w) = f (X (x+y)) :=
    hf _ _ (fun i hi => by rw [applyEach,orbitMap,← he _ hi,hx])
  simp_rw [hi]
  exact hy (fun x => f (X x)) M (fun x => hm (X x))


end DF.Tensor
end FourTerm
