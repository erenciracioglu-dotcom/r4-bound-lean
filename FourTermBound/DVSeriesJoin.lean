module

public import FourTermBound.DVSeriesPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {β : Type} (G : Blocks n m l)
variable (V : Progressions n)

variable (S₀ : Fin m → ℝ) (w : Fin n → Residue j q)
  (z : Fin m → Pos j → ℤ)

def family (a : ℝ) : Bundle (Fin m) j where
  scale := S₀
  side i := period (S₀ i) a
  F i := factorAt (S₀ i) (unitBlock G V j i) (pack G w i)
  c i := transform (unitBlock G V j i).all (mask (pack G w i)).weight poly (period (S₀ i) a)

lemma family_sound
    (hv : ∀ i, ∃ L, Valid (unitBlock G V j i) L (S₀ i) a) (hr : a^4 ≤ R) :
    (family G V S₀ w a).Sound a R := by
  intro i
  obtain ⟨_,hi⟩ := hv i
  exact hi.estimate _ hr

namespace Bundle
variable {ι κ : Type} [Fintype ι] [Fintype κ] (P : Bundle ι j) (Q : Bundle κ j)

def join : Bundle (ι ⊕ κ) j where
  scale := Sum.elim P.scale Q.scale
  side := Sum.elim P.side Q.side
  F := Sum.elim P.F Q.F
  c := Sum.elim P.c Q.c

omit [Fintype ι] [Fintype κ] in
lemma join_sound (hp : P.Sound a R) (hq : Q.Sound a R) :
    (P.join Q).Sound a R := by
  rintro (i|k)
  · exact hp i
  exact hq k

lemma join_original (z : Words (ι ⊕ κ) j) :
    (P.join Q).original z = P.original (z ∘ Sum.inl) * Q.original (z ∘ Sum.inr) := by
  rw [original,Fintype.prod_sum_type]
  rfl

end Bundle
end Series
end Cubes
end FourTerm
