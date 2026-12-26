module

public import FourTermBound.DVDCRecovery
public import FourTermBound.DVDCCharacterMask
public import FourTermBound.DVDCTorusTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

open DI DI.Cover
variable {D : ℕ} {g : Residue J → ℝ}

open Grid
variable {u v U φ : Residue J → ℝ} {χ : Residue J → ℂ} {p R A : ℝ}

/-- Only the values of a test on the actual integer representatives matter.
Reserve one horizontal coordinate for the mask. -/
def Probe (D : ℕ) (t : ℝ) (J : Box) (U : Residue J → ℝ) :=
  ∃ (d k : ℕ) (F : Test d k) (V : Orbit J.n d k),
    GroupSize D t (d+1) k ∧ Data F (localCost D t/2) ∧
      ∀ x, V.test F (read J x) = U x

def Admissible (D : ℕ) (t : ℝ) (J : Box) (U : Residue J → ℝ) :=
  ∃ (A : Item) (V : Orbit J.n A.d A.k), A.allowed D (localCost D t) t ∧
    ∀ x, V.test A.F (read J x) = U x

lemma Probe.cap (h : Probe D t J U) : Capped U 1 := by
  obtain ⟨d,k,F,V,_,_,h⟩ := h
  have hh (x) : 0 ≤ U x ∧ U x ≤ 1 := by rw [← h]; exact F.cap _ _
  exact ⟨fun x => (hh x).1,fun x => (hh x).2⟩

lemma Probe.full (h : Probe D t J U) : Admissible D t J U := by
  obtain ⟨d,k,F,V,⟨hd,hk⟩,hf,hu⟩ := h
  refine ⟨⟨d,k,F⟩,V,⟨⟨?_,hk⟩,hf.increase (by linarith only [hf.large])⟩,hu⟩
  exact le_trans (Nat.cast_le.mpr (Nat.le_succ d)) hd

lemma Probe.part (h : Probe D t J U) (hc : Char χ) (i s : Bool) :
    Admissible D t J (fun x => mask χ i s x * U x) := by
  obtain ⟨d,k,F,V,hd,hf,hu⟩ := h
  obtain ⟨F',V',hf',he⟩ := hc.multiply (project J) i s V hf
  refine ⟨⟨d+1,k,F'⟩,V',⟨hd,hf'.increase (by linarith only [hf.large])⟩,fun x => ?_⟩
  change V'.test F' (read J x) = _
  rw [he,project_read,hu]

lemma linear_probe (ht : Torus p U) (hp : 10 ≤ p)
    (hd : 2*p+1 ≤ fmt D (complexity t) 120 18)
    (hk : 0 ≤ fmt D (complexity t) 8 1) (hb : 4*p ≤ localCost D t) : Probe D t J U := by
  obtain ⟨m,F,V,hf,he⟩ := ht.encode hp (project J)
  refine ⟨m,0,F,V,⟨?_,by simpa using hk⟩,hf.increase (by linarith only [hb]),?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [hf.horiz,hd]
  intro x
  rw [he,project_read]

end DC
end FourTerm
