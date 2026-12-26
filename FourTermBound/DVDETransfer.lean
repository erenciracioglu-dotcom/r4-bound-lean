module

public import FourTermBound.DVDEModePair
public import FourTermBound.DVDEReindex
public import FourTermBound.DVDEFull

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

open DJ
variable {F : Test d k} {g : Orbit n d k} {j : Pt k} {T : Vec d → ℂ}
  {P P' : Progressions n}

open DD DH
open DH.ScalarPartner

variable {w z : Pt n} {l l' : Pt d}

open Control Smoothing
variable {s : Set (Pt n)} {H : Forms n}

lemma transfer (P : Progressions n) {f : Pt n → ℝ} (hf : Affine f) :
    ∃ u : Pt n → ℝ, Affine u ∧ ∀ z, u (P.point z) = f z := by
  obtain ⟨c,u,rfl⟩ := hf
  have hp : (P.step:ℝ) ≠ 0 := by exact_mod_cast P.positive.ne'
  refine ⟨fun x => c + ∑ i, u i / P.step * ((x i:ℝ)-P.base i),
    (Affine.const _).add (Affine.sum univ _ fun i =>
      ((Affine.coord i).sub (.const _)).mul_left _),?_⟩
  intro z
  simp only [form,Progressions.point,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_sub_cancel_left]
  exact congrArg (c+·) (sum_congr rfl fun i _ => by field_simp)

lemma transport (P : Progressions n) (hh : LinearForms H) :
    ∃ T : Forms n, LinearForms T ∧ T.card ≤ H.card ∧
      ∀ r z w, Together T r (P.point z) (P.point w) → Together H r z w := by
  choose! U hu he using fun f hf => transfer P (hh f hf)
  refine ⟨H.image U,?_,card_image_le,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact hu f hf
  intro r z w ht f hf
  simpa only [he f hf] using ht _ (mem_image_of_mem U hf)

def Tracked (s : Set (Pt n)) (F : Test d k) (g : Orbit n d k) (j : Pt k) (L : ℝ) :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ exp L →
    ∃ T : Forms n, LinearForms T ∧ T.card ≤ n+n+d+1 ∧
      ∀ z ∈ s, ∀ w ∈ s, Together T (exp (-(100*L))) z w →
        ∀ u v : Pt d, Bounded (g.X w-asReal u) 1 →
          Bounded ((g.X z-asReal v)-(g.X w-asReal u)) (1/4) →
        ModSmall q (exp (-(70*L))) (rowValue j (adjusted F.G g z v - adjusted F.G g w u))

lemma Tracked.restrict {t : Set (Pt n)} (h : Tracked s F g j L) (ht : t ⊆ s) :
    Tracked t F g j L := by
  intro q hq hv
  obtain ⟨T,h₁,h₂,he⟩ := h q hq hv
  exact ⟨T,h₁,h₂,fun z hz w hw => he z (ht hz) w (ht hw)⟩

theorem track (h : Pieces.Valid P.box d L) (hg : LowLaw (projectedLaw F.G j) L)
    (hs : ∀ x ∈ s, ∃ z, Sized P.box (exp L) z ∧ P.point z = x)
    (C : Record P F g j L) : Tracked s F g j L := by
  obtain ⟨B⟩ := pieces (I:=P.box) (g:=P.reindex g) (center_poly _ _) C
  intro q hq hv
  obtain ⟨T,ht,hc,he⟩ := transport P (B.args_affine q)
  refine ⟨T,ht,hc.trans (B.args_size _),?_⟩
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := hs x hx
  obtain ⟨w,hw,rfl⟩ := hs y hy
  intro h₀ u v hu hm
  rw [row_sub,after_row,after_row]
  exact B.response h hg hz hw hq hv (he _ z w h₀) u v hu hm

end DE
end FourTerm
