module

public import FourTermBound.DVDETrackChild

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

/-- Stage e of a branch. The same forms are retained during steps in the span. -/
structure Position (I : Box) (b : ℝ) (F : Test d k) (g : Orbit I.n d k) (D : ℕ) (o : Pt I.n)
    (e : ℕ) where
  S : DK.Frame k
  rows : Memory (cell I D o) F g S (b^5) (scale b)
  U : Forms I.n
  linear : LinearForms U
  size : (U.card:ℝ) ≤ b^3
  fixed : ∀ j T, Known S j → DJ.Mode F b j T →
    Stable (cell I D o) U (scale b) (modeValue g j T)
  t : ℕ
  stretch : Stretch I (Torus.slopes U) (b^21) D t
  account : (e:ℝ)+S.free.card*b^25 ≤ k*b^25+t

variable (h : Setting I b)
include h

lemma restart (hf : Data F b) (hs : Memory (cell I D o) F g S (b^5) (scale b))
    (ha : (e:ℝ)+S.free.card*b^25 ≤ k*b^25) : Nonempty (Position I b F g D o e) := by
  have hb := h.base
  obtain ⟨U,hl,hw,ht⟩ := hs.stable (large hb) hf.central
    (by linarith only [scale_low hb,basic hb (by decide : 0 < 6),hb])
  exact ⟨⟨S,hs,U,hl,width hb h.dim hf.horiz hf.central hw,ht,0,Stretch.first _ _
    ((large hb).trans (basic hb (by decide))),by simpa using ha⟩⟩

lemma initial (hf : Data F b) (g : Orbit I.n d k) (D : ℕ) (o : Pt I.n) :
    Nonempty (Position I b F g D o 0) := by
  have hb := h.base
  apply restart h hf (Memory.start _ _ _ (by positivity) _)
  simp [DK.Frame.start]

variable (C : Position I b F g D o e)

include C
lemma Position.end_bound (hf : Data F b) : e < depth b := by
  have hb := h.base
  have hc := count hb C.size C.stretch.count
  have hk := allowance hb hf.central
  have hn : 0 ≤ (C.S.free.card:ℝ)*b^25 := by positivity
  have he : (e:ℝ) < depth b := by
    linarith only [hc,hk,C.account,hn]
  exact_mod_cast he

lemma Position.new_row (hf : Data F b) (hj : ¬ Known C.S j) (ht : DJ.Mode F b j T)
    (hs : Tracked (cell I D o) F g j (scale b)) (hp : Matches D p o) :
    Nonempty (Position I b F g (D*q) p (e+1)) := by
  obtain ⟨S',hm,he⟩ := C.rows.add hj hs ht.small
  apply restart h hf (hm.restrict (cell_subset hp))
  have hh : (S'.free.card:ℝ)+1 = C.S.free.card := by exact_mod_cast he
  push_cast
  linarith only [C.account,count h.base C.size C.stretch.count,
    congrArg (fun x : ℝ => x*b^25) hh]

end Branch

end DE
end FourTerm
