module

public import FourTermBound.DVDFConcrete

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

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


omit [Fintype β] in
lemma System.small (h : System L) (hw : ∀ i ∈ t, w i ∈ cube n (L i)) :
    ∃ x ∈ cube n (period L t), Encodes L t w x := by
  obtain ⟨p,hp⟩ := h.represent hw
  exact ⟨_,rems_mem (h.period_pos t) p,(h.recognize hp).mpr (match_rems _ _)⟩

omit [Fintype β] in
lemma System.small_path (h : System L) {Y : β → DI.Sample.Path n m}
    (hy : ∀ i ∈ t, Y i ∈ roads n m (L i)) :
    ∃ A ∈ roads n m (period L t), ∀ i ∈ t, reduce (L i) A = Y i := by
  obtain ⟨x,hx,he⟩ := h.small (w:=fun i => (Y i).2)
    (fun i hi => (mem_product.mp (hy i hi)).2)
  have hh j := h.small (t:=t) (w:=fun i => (Y i).1 j)
    (fun i hi => Fintype.mem_piFinset.mp (mem_product.mp (hy i hi)).1 j)
  choose A hA hA' using hh
  exact ⟨(A,x),mem_product.mpr ⟨Fintype.mem_piFinset.mpr hA,hx⟩,
    fun i hi => Prod.ext (funext fun j => hA' j i hi) (he i hi)⟩

lemma fixed_sum (q : ℕ) (x z : Pt n) :
    rems q (x + rems q z) = rems q (x+z) :=
  (matches_iff _ _ _).mp ((Matches.same _ x).add (match_rems _ z))

lemma fixed_path (q : ℕ) (A Z : DI.Sample.Path n m) :
    reduce q (A+reduce q Z) = reduce q (A+Z) :=
  Prod.ext (funext fun i => fixed_sum q (A.1 i) (Z.1 i)) (fixed_sum q A.2 Z.2)

lemma fixed_road {A : DI.Sample.Path n m} (h : A ∈ roads n m q) : reduce q A = A :=
  Prod.ext (funext fun i => fixed (Fintype.mem_piFinset.mp (mem_product.mp h).1 i))
    (fixed (mem_product.mp h).2)


end DF.Residues
end FourTerm
