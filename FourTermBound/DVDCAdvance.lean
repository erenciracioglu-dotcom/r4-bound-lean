module

public import FourTermBound.DVDCColumns
public import FourTermBound.DVDCMost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

variable {σ : ℝ}

def Capped (f : G → ℝ) (R : ℝ) := (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ R)

/-- One-column comparison, uniformly over the nonnegative function
obtained from all earlier columns. -/
def Linear (q : ℕ) (R η ρ : ℝ) (f : G → ℝ) :=
  ∀ W : G → ℝ, Capped W (R^q) →
    Most ρ (fun y => step W f y ≤ (1+η)*av W + η^2)

lemma step_le (hf : Capped f R) (hw : ∀ x, 0 ≤ W x) (y : G) :
    step W f y ≤ R * av W := by
  rw [step,← av_mul]
  exact av_mono fun x => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hf.2 _) (hw _)

lemma Linear.advance (h : Linear q R η ρ f) (hq : 0 < q) (hR : 1 ≤ R) (he : 0 ≤ η)
    (hr : ρ*R^q ≤ η) (hf : Capped f R) (hw : Capped W (R^q)) :
    av (fun y => (step W f y+η)^q) ≤ (1+2*η)^q * (av W+η)^q := by
  refine av_raise hq hR he (add_nonneg (av_nonneg hw.1) he) hr (h W hw)
    (fun y => add_nonneg (av_nonneg (fun x => mul_nonneg (hw.1 x) (hf.1 _))) he) ?_ ?_
  · intro y
    rw [mul_add]
    exact add_le_add (step_le hf hw.1 y) (le_mul_of_one_le_left he hR)
  intro y hy
  linarith only [hy]

theorem Linear.iterate (h : Linear q R η ρ f) (hq : 0 < q) (hR : 1 ≤ R)
    (he : 0 ≤ η) (hr : ρ*R^q ≤ η) (hf : Capped f R) (s : Finset (Fin q)) :
    av (fun Y : Fin q → G => (av (line f s Y)+η)^q) ≤
      ((1+2*η)^q)^s.card * (1+η)^q := by
  induction s using Finset.induction_on with
  | empty =>
    have hh (Y : Fin q → G) : line f ∅ Y = fun _ => 1 := funext fun _ => prod_empty
    simp only [hh,av_const,card_empty,pow_zero,one_mul,le_refl]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,replace_mean i]
    simp only [insert_mean hi]
    have hh (Y : Fin q → G) := h.advance hq hR he hr hf
      (W:=line f s Y) ⟨line_nonneg hf.1 _ _,line_cap hR hf.1 hf.2 _ _⟩
    apply (av_mono hh).trans
    rw [av_mul]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem Linear.grid (h : Linear q R η ρ f) (hq : 0 < q) (hR : 1 ≤ R)
    (he : 0 ≤ η) (hr : ρ*R^q ≤ η) (hf : Capped f R) :
    tile q f ≤ ((1+2*η)^q)^q * (1+η)^q := by
  have hh := h.iterate hq hR he hr hf univ
  rw [card_univ,Fintype.card_fin] at hh
  rw [tile_power]
  exact (av_mono fun Y => pow_le_pow_left₀ (av_nonneg (line_nonneg hf.1 univ Y))
    (le_add_of_nonneg_right he) q).trans hh

end DC
end FourTerm
