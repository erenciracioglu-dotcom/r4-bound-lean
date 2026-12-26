module

public import FourTermBound.DVDGSwap
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

namespace Axes
variable (A B : Axes m) (V : Progressions m)

def window := Ico (0:ℤ) (V.len A.i) ×ˢ Ico (0:ℤ) (V.len A.j)
lemma window_pos : (A.window V).Nonempty := by
  refine ⟨(0,0),mem_product.mpr ⟨mem_Ico.mpr ⟨le_rfl,?_⟩,mem_Ico.mpr ⟨le_rfl,?_⟩⟩⟩
  · exact Int.natCast_pos.mpr (V.nonempty A.i)
  exact Int.natCast_pos.mpr (V.nonempty A.j)

lemma window_size : (A.window V).card = V.len A.i * V.len A.j := by
  simp [window,Int.card_Ico]

lemma preserves {p : Fin m → Finset ℤ} {x : Pt m}
    (hx : x ∈ Fintype.piFinset p) (hz : z ∈ p A.i ×ˢ p A.j) :
    A.put x z ∈ Fintype.piFinset p := by
  rw [Fintype.mem_piFinset]
  intro j
  unfold put
  split
  next he => subst j; exact (mem_product.mp hz).1
  split
  next he => subst j; exact (mem_product.mp hz).2
  exact Fintype.mem_piFinset.mp hx j

lemma pull {p : Fin m → Finset ℤ} {x : Pt m} (hx : x ∈ Fintype.piFinset p) :
    A.get x ∈ p A.i ×ˢ p A.j :=
  mem_product.mpr ⟨Fintype.mem_piFinset.mp hx _,Fintype.mem_piFinset.mp hx _⟩

lemma replace (f : Pt m → ℂ) :
    cavg V.box.sites f =
      cavg V.box.sites (fun x => cavg (A.window V) (fun z => f (A.put x z))) :=
  cavg_resample (A.window_pos V) A.put A.get
    (fun _ hx _ hz => A.preserves (p:=fun j => Ico 0 (V.len j:ℤ)) hx hz)
    (fun _ hx => A.pull (p:=fun j => Ico 0 (V.len j:ℤ)) hx) A.back A.read f

def Separate := A.i ≠ B.i ∧ A.i ≠ B.j ∧ A.j ≠ B.i ∧ A.j ≠ B.j

def base (x : Pt m) := B.put (A.put x 0) 0

def inc (z : Pair) : Pt m :=
  fun j => (if j = A.i then z.1 else 0) + (if j = A.j then z.2 else 0)

lemma split (h : A.Separate B) (x : Pt m) (z w : Pair) :
    B.put (A.put x z) w = A.base B x + A.inc z + B.inc w := by
  ext j
  by_cases h₁ : j = A.i
  · subst j
    simp [base,put,inc,h.1,h.2.1,A.ne]
  by_cases h₂ : j = A.j
  · subst j
    simp [base,put,inc,h.2.2.1,h.2.2.2,A.ne.symm]
  by_cases h₃ : j = B.i
  · subst j
    simp [base,put,inc,h₁,h₂,B.ne]
  simp [base,put,inc,h₁,h₂,h₃]
  split <;> simp

lemma pair_average (h : A.Separate B) (f : Pt m → ℂ) :
    cavg V.box.sites f = cavg V.box.sites fun x =>
      cavg (A.window V) fun z => cavg (B.window V) fun w =>
        f (A.base B x + A.inc z + B.inc w) := by
  rw [B.replace V f,A.replace V (fun x => cavg _ _)]
  simp only [A.split B h]

end Axes

end DG
end FourTerm
