module

public import FourTermBound.DVDFRegister
public import FourTermBound.DVDFCylinderMerge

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

open Tensor.Peel

lemma paste (hc : D.Coprime q) (x z : Pt n) : ∃ p, Matches D p x ∧ Matches q p z := by
  have he := Nat.gcd_eq_gcd_ab D q
  rw [hc.gcd_eq_one,Nat.cast_one] at he
  let p := fun i => x i + D*(D.gcdA q*(z i-x i))
  refine ⟨p,fun i => ⟨D.gcdA q*(z i-x i),?_⟩,fun i => ⟨D.gcdB q*(x i-z i),?_⟩⟩
  · simp [p]
  dsimp only [p]
  linear_combination (x i-z i) * he

lemma System.represent (h : System L) (hw : ∀ i ∈ t, w i ∈ cube n (L i)) :
    ∃ p, Encodes L t w p := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp [Encodes]⟩
  | @insert i t hi ih =>
    obtain ⟨p,hp⟩ := ih (fun j hj => hw j (mem_insert_of_mem hj))
    obtain ⟨o,ho,hs⟩ := paste (h.coprime hi) (w i) p
    refine ⟨o,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hh
    · exact ((matches_iff _ _ _).mp ho).trans (fixed (hw _ (mem_insert_self _ _)))
    exact (h.recognize hp).mpr hs j hh

lemma System.extend (h : System L) (hp : Encodes L t w p) (hu : u ⊆ s \ t)
    (hy : ∀ i ∈ u, y i ∈ cube n (L i)) :
    ∃ o, Matches (period L t) o p ∧ Encodes L (t ∪ u) (both t w y) o := by
  have hd : Disjoint t u := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 hi
  obtain ⟨z,hz⟩ := h.represent hy
  obtain ⟨o,ho,he⟩ := paste (h.disjoint hd) p z
  refine ⟨o,ho,fun i hi => ?_⟩
  rcases mem_union.mp hi with ht|hh
  · rw [both,ite_eq_left ht]
    exact (h.recognize hp).mpr ho _ ht
  rw [both,ite_eq_right (mem_sdiff.mp (hu hh)).2]
  exact (h.recognize hz).mpr he _ hh

lemma period_union (L : β → ℕ) (hu : u ⊆ s \ t) :
    period L (t ∪ u) = period L t * period L u :=
  prod_union (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 hi)


end DF.Residues
end FourTerm
