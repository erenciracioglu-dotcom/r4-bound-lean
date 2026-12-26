module

public import FourTermBound.DVDCAdvance
public import FourTermBound.DVDCGridPrice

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

omit [Fintype G] [AddCommGroup G] in
lemma Capped.blend (h : Capped g R) (hr : 1 ≤ R) (d : Bool) : Capped (blend d g) R := by
  cases d
  · exact h
  constructor <;> intro x <;> simp only [DC.blend,ite_true] <;>
    linarith only [h.1 x,h.2 x,hr]

lemma Linear.blend (h : Linear q R η ρ g) (he : 0 ≤ η) (d : Bool) :
    Linear q R η ρ (blend d g) := by
  cases d
  · exact h
  intro W hw
  apply (h W hw).weaken
  intro y hy
  have hh (x : G) : W x * DC.blend true g (x + y) =
      3/4*W x + (1/4)*(W x * g (x+y)) := by
    simp only [DC.blend,ite_true]
    ring
  rw [step]
  simp only [hh,av_add,av_mul]
  unfold step at hy
  linarith only [hy,mul_nonneg he (av_nonneg hw.1),sq_nonneg η]

lemma tile_cap (h : Capped f R) (hR : 1 ≤ R) (q : ℕ) : tile q f ≤ R^(q*q) := by
  rw [tile_power,pow_mul]
  apply av_bound
  intro Y
  exact pow_le_pow_left₀ (av_nonneg (line_nonneg h.1 _ _))
    (av_bound (line_cap hR h.1 h.2 _ _)) _

/-- Two bad-set costs are paid, one on a single column and one on
the common shift linking the two roots. -/
structure Fees (q : ℕ) (R η ρ σ : ℝ) : Prop where
  pos : 0 < q
  base : 1 ≤ R
  slack : 0 ≤ η
  column : ρ * R^q ≤ η
  roots : σ * R^(q*q) ≤ η

def Paired (q : ℕ) (R η ρ σ : ℝ) (f : G → ℝ) :=
  Most σ (fun h => Linear q R η ρ (togetherAt f h))

lemma Paired.grids (h : Paired q R η ρ σ f) (hp : Fees q R η ρ σ)
    (hf : ∀ h, Capped (togetherAt f h) R) (d : Bool) :
    grid q d f ≤ (((1+2*η)^q)^2)^q := by
  have he := hp.slack
  have hu : 0 ≤ R := zero_le_one.trans hp.base
  rw [grid_average]
  apply le_trans (Most.bound (f:=fun h => tile q (blend d (togetherAt f h))) h
    (show 0 ≤ ((1+2*η)^q)^q * (1+η)^q by positivity)
    (show 0 ≤ R^(q*q) by positivity) ?_ ?_)
  · exact (add_le_add_right hp.roots _).trans (grid_price hp.pos he)
  · intro y hy
    exact (hy.blend he d).grid hp.pos hp.base he hp.column ((hf _).blend hp.base d)
  exact fun _ => tile_cap ((hf _).blend hp.base d) hp.base q

end DC
end FourTerm
