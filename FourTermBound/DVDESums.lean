module

public import FourTermBound.DVDESeparate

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

variable {z w : Pt I.n}

variable {A : Pt m →+ Vec I.n} {p : Pt m}

/-- Subset sums accumulated while the same linear list is in use. -/
def Sums (I : Box) (A : Pt m →+ Vec I.n) (L : ℝ) (D t : ℕ) : Prop :=
  ∃ S : Finset (Pt m), S.card = 2^t ∧ ∀ s ∈ S,
    (∀ i, |(s i:ℝ)| ≤ t * exp L) ∧ NearGrid I D (t * exp (2*L)) (A s)

lemma Sums.start (A : Pt m →+ Vec I.n) (L : ℝ) (D : ℕ) : Sums I A L D 0 := by
  refine ⟨{0},by simp,?_⟩
  simp only [mem_singleton,forall_eq,Nat.cast_zero,zero_mul,map_zero]
  exact ⟨fun i => by simp,NearGrid.zero _ _⟩

lemma Sums.advance (hs : Sums I A L D t) (h : Step I D Q L (A p))
    (hp : ∀ i, |(p i:ℝ)| ≤ exp L) (ht : 2*(t:ℝ) ≤ exp (2*L)) :
    Sums I A L Q (t+1) := by
  obtain ⟨S,hc,hb⟩ := hs
  let T := S.image fun s => s + p
  have hi : T.card = S.card := card_image_of_injective _ (add_left_injective p)
  have hd : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro r hr ht'
    obtain ⟨s,hj,rfl⟩ := mem_image.mp ht'
    apply h.fresh
    have hm := ((hb _ hr).2.minus (hb _ hj).2)
    rw [map_add,add_sub_cancel_left] at hm
    apply hm.raise
    rw [show 4*L = 2*L + 2*L by ring,exp_add]
    linarith only [mul_le_mul_of_nonneg_right ht (exp_pos (2*L)).le]
  refine ⟨S ∪ T,by rw [card_union_of_disjoint hd,hi,hc,pow_succ,mul_two],?_⟩
  intro r hr
  rw [Nat.cast_add,Nat.cast_one]
  simp only [add_mul,one_mul]
  rcases mem_union.mp hr with hr|hr
  · obtain ⟨hh,hy⟩ := hb _ hr
    refine ⟨fun i => (hh i).trans (by linarith only [exp_pos L]),?_⟩
    exact (hy.later h.multiple h.pos).raise (by linarith only [exp_pos (2*L)])
  obtain ⟨s,hj,rfl⟩ := mem_image.mp hr
  obtain ⟨hh,hy⟩ := hb s hj
  constructor
  · intro i
    rw [Pi.add_apply,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hh i) (hp i))
  rw [map_add]
  exact (hy.later h.multiple h.pos).plus h.more

end DE
end FourTerm
