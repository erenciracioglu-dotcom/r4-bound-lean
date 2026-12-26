module

public import FourTermBound.DVDNChart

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

def restrict (V : Progressions n) (e : Fin m → Fin n) : Progressions m where
  step := V.step
  positive := V.positive
  base i := V.base (e i)
  len i := V.len (e i)
  nonempty i := V.nonempty (e i)

variable {D : Box} {V : Progressions D.n}

def longPart (h : DI.Slice (B p) D V) (e : Fin m → Fin D.n)
    (he : ∀ i, D.H (e i) = T p) : LongSlice p V.step m where
  start i := (V.base (e i)).toNat
  len i := V.len (e i)
  positive := V.positive
  small := h.step
  length i := by simpa only [he i] using h.length (e i)
  last i := by
    have hh := h.last (e i)
    rw [he i,mul_sub,mul_one,mul_comm (V.step:ℤ)] at hh
    have hg := (h.base (e i)).1
    have hq : ((V.base (e i)).toNat:ℤ) + (V.len (e i):ℤ)*V.step < (T p:ℤ)+V.step := by
      rw [Int.toNat_of_nonneg hg]
      linarith only [hh]
    exact_mod_cast hq

lemma actualPart (h : DI.Slice (B p) D V) {c : Vec d} (R : Sheets p w U c)
    (e : Fin R.n → Fin D.n) (he : ∀ i, D.H (e i) = side (B p) R.R R.N i) :
    Slice (B p) (T p) R.R (restrict V e) R.N := by
  have hh (i : Fin R.n) : Side (B p) (restrict V e) i (unit R.R R.N i) := by
    constructor
    · intro u hu
      have ha := ((restrict V e).mem_support _).mp hu i
      obtain ⟨hl,hr⟩ := mem_Ico.mp (h.at_axis (e i) ha)
      rw [he i] at hr
      exact ⟨hl,by exact_mod_cast hr⟩
    · have ht := h.length (e i)
      rw [he i] at ht
      exact ht
  refine ⟨R.size,R.limit,R.origin,h.step,fun i => ?_,fun i j => ⟨?_,?_⟩⟩
  · simpa only [unit_r] using hh (R.R.r i)
  · simpa only [unit_x] using hh (R.R.x i j)
  · simpa only [unit_y] using hh (R.R.y i j)

end DN
end FourTerm
