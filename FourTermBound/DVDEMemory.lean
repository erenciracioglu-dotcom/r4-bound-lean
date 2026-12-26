module

public import FourTermBound.DVDETransfer
public import FourTermBound.DVDEFrame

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

open DK Signal.Selection
variable {S : Frame k} {B : ℝ}

/-- Nonfree positions are precisely the independent projections recorded so far. -/
structure Memory (s : Set (Pt n)) (F : Test d k) (g : Orbit n d k) (S : Frame k)
    (B L : ℝ) : Prop where
  low : S.good B
  seen : ∀ i, i ∉ S.free → Tracked s F g (S.M i) L

lemma Memory.start (s : Set (Pt n)) (F : Test d k) (g : Orbit n d k)
    (hb : 0 ≤ B) (L : ℝ) : Memory s F g (Frame.start k) B L :=
  ⟨Frame.start_good hb,fun i hi => (hi (mem_univ i)).elim⟩

lemma Memory.restrict {t : Set (Pt n)} (h : Memory s F g S B L) (ht : t ⊆ s) :
    Memory t F g S B L :=
  ⟨h.low,fun i hi => (h.seen i hi).restrict ht⟩

lemma Memory.add (h : Memory s F g S B L) (hj : ¬ Known S j)
    (he : Tracked s F g j L) (hu : smallRow j (exp B)) :
    ∃ S' : Frame k, Memory s F g S' B L ∧ S'.free.card+1=S.free.card := by
  unfold Known at hj
  push Not at hj
  obtain ⟨i,hi,hp⟩ := S.pivot j hj
  let S' : Frame k := ⟨S.M.updateRow i j,hp,S.free.erase i⟩
  refine ⟨S',⟨?_,?_⟩,card_erase_add_one hi⟩
  · intro l
    by_cases hl : l = i
    · subst l
      simpa only [S',Matrix.updateRow_self] using hu
    simpa only [S',Matrix.updateRow_ne hl] using h.low l
  intro l hl
  by_cases ht : l = i
  · subst l
    simpa only [S',Matrix.updateRow_self] using he
  have ha : l ∉ S.free := fun h₁ => hl (mem_erase.mpr ⟨ht,h₁⟩)
  simpa only [S',Matrix.updateRow_ne ht] using h.seen l ha

def Answers (s : Set (Pt n)) (F : Test d k) (g : Orbit n d k) (j : Pt k)
    (L : ℝ) (q : ℕ) (T : Forms n) :=
  ∀ z ∈ s, ∀ w ∈ s, Together T (exp (-(100*L))) z w →
    ∀ u v : Pt d, Bounded (g.X w-asReal u) 1 →
    Bounded ((g.X z-asReal v)-(g.X w-asReal u)) (1/4) →
    ModSmall q (exp (-(70*L))) (rowValue j (adjusted F.G g z v - adjusted F.G g w u))

theorem Memory.collect (h : Memory s F g S B L) (hq : 0 < q) (hc : (q:ℝ) ≤ exp L) :
    ∃ T : Forms n, LinearForms T ∧ T.card ≤ k*(n+n+d+1) ∧
      ∀ i, i ∉ S.free → Answers s F g (S.M i) L q T := by
  have hp (i : Fin k) : ∃ T : Forms n, LinearForms T ∧ T.card ≤ n+n+d+1 ∧
      (i ∉ S.free → Answers s F g (S.M i) L q T) := by
    by_cases hi : i ∈ S.free
    · exact ⟨∅,fun _ hx => (notMem_empty _ hx).elim,by simp,fun hh => (hh hi).elim⟩
    obtain ⟨T,ht,hm,he⟩ := h.seen i hi q hq hc
    exact ⟨T,ht,hm,fun _ => he⟩
  choose U hu hm he using hp
  refine ⟨univ.biUnion U,?_,?_,?_⟩
  · intro f hf
    obtain ⟨i,_,hh⟩ := mem_biUnion.mp hf
    exact hu i _ hh
  · apply card_biUnion_le.trans
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hm i)
  intro i hi z hz w hw ht
  exact he i hi z hz w hw (ht.mono (fun f hf => mem_biUnion.mpr ⟨i,mem_univ i,hf⟩))

end DE
end FourTerm
