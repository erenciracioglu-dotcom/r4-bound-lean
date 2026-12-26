module

public import FourTermBound.DVClosedPieces
public import FourTermBound.DVRealLower
public import FourTermBound.DVLongBands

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Parts DQ

variable {M : ℕ} {s : Vec I.n} {e : Vec 32} {t' : Vec (rest p A.a)}

lemma band_cells {V : Progressions I.n} (hv : DI.Slice b I V) (F : Fin n → Fin I.n)
    (hF : ∀ i, I.H (F i) = T p) (ht : (V.step:ℝ) ≤ T p) (v : Vec n) :
    v ∈ (Band.atSlice hv F hF ht).region ↔ ∀ i, Cell V (F i) (v i*T p) := by
  have hb (i) : ((V.base (F i)).toNat:ℝ) = (V.base (F i):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hv.base (F i)).1
  simp only [Band.region,Set.mem_Icc,Pi.le_def,Pi.add_apply,Band.atSlice,hb,
    ← add_div,div_le_iff₀ (time_pos p),le_div_iff₀ (time_pos p),Cell,forall_and]

def joined (s : Vec I.n) (e : Vec 32) (t : Vec (rest p A.a)) : Vec A.longs :=
  Fin.append (Fin.append s e) t

lemma all_three {i j k : ℕ} (V : Fin (i+j+k) → ℝ → Prop)
    (x : Vec i) (y : Vec j) (z : Vec k) :
    (∀ a, V a (Fin.append (Fin.append x y) z a)) ↔
    (∀ a, V (Fin.castAdd k (Fin.castAdd j a)) (x a)) ∧
    (∀ a, V (Fin.castAdd k (Fin.natAdd i a)) (y a)) ∧
    (∀ a, V (Fin.natAdd (i+j) a) (z a)) := by
  constructor
  · intro h
    exact ⟨fun a => by simpa using h (Fin.castAdd k (Fin.castAdd j a)),
      fun a => by simpa using h (Fin.castAdd k (Fin.natAdd i a)),
      fun a => by simpa using h (Fin.natAdd (i+j) a)⟩
  rintro ⟨h₁,h₂,h₃⟩
  refine Fin.addCases (Fin.addCases ?_ ?_) ?_
  · intro a; simpa using h₃ a
  · intro a; simpa using h₁ a
  intro a; simpa using h₂ a

lemma in_cells :
    J.occupies s e t' ↔ ∀ i : Fin A.longs,
      Cell J.V (Fin.castAdd A.actual i) (joined (A:=A) s e t' i*T p) := by
  rw [occupies,primary,extra,paired,band_cells,band_cells,band_cells]
  exact (all_three (fun i z => Cell J.V (Fin.castAdd A.actual i) (z*T p)) s e t').symm

end Segment
end DN
end FourTerm
