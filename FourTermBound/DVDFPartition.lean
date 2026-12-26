module

public import FourTermBound.DVDFInterval

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DF.Mesh
variable {I : Box} {g h j t x y : ℕ} {a b : ℝ}

variable {X Y : Pt I.n} {V : Progressions I.n}


structure Partition (I : Box) (b : ℝ) where
  step : Fin I.n → ℕ
  pos : ∀ i, 0 < step i
  le : ∀ i, step i ≤ I.H i
  small : ∀ i, 2*(step i:ℝ) ≤ exp (-(500*b))*I.H i
  large : ∀ i, (I.H i:ℝ)*exp (-(700*b)) ≤ step i

namespace Partition
variable (P : Partition I b)

def index (X : Pt I.n) (i : Fin I.n) := tag (P.step i) (I.H i) (X i).toNat
def label (X : Pt I.n) : Pt I.n := fun i => P.index X i

lemma below (X : Pt I.n) (i : Fin I.n) : P.index X i < I.H i/P.step i :=
  fits (P.pos i) (P.le i) _

def block (X : Pt I.n) : Progressions I.n where
  step := 1
  positive := Nat.one_pos
  base i := ↑(P.index X i * P.step i:ℕ)
  len i := len (P.step i) (I.H i) (P.index X i)
  nonempty i := (P.pos i).trans_le (size (P.pos i) (P.below X i)).1

lemma support (X : Pt I.n) :
    (P.block X).support = I.sites.filter (fun Y => P.label Y = P.label X) := by
  ext Y
  rw [(P.block X).mem_support,mem_filter,I.mem,funext_iff,← forall_and]
  apply forall_congr'
  intro i
  simp only [Progressions.axis,mem_image,block,Nat.cast_one,one_mul,label,Int.natCast_inj]
  exact (int_iff (P.pos i) (P.below X i) (Y i)).symm

lemma subset (X : Pt I.n) : (P.block X).support ⊆ I.sites := by
  rw [P.support]
  exact filter_subset _ _

lemma self (hx : X ∈ I.sites) : X ∈ (P.block X).support := by
  rw [P.support]
  exact mem_filter.mpr ⟨hx,rfl⟩

lemma side (X : Pt I.n) (i : Fin I.n) :
    (I.H i:ℝ)*exp (-(700*b)) ≤ (P.block X).len i ∧
    ((P.block X).len i:ℝ) ≤ exp (-(500*b))*I.H i := by
  obtain ⟨ha,ha'⟩ := size (P.pos i) (P.below X i)
  exact ⟨(P.large i).trans (Nat.cast_le.mpr ha),
    le_trans (by exact_mod_cast ha' : (↑(len _ _ _):ℝ) ≤ 2*(P.step i:ℝ)) (P.small i)⟩

lemma long (hl : I.Long (b^22)) (X : Pt I.n) : (P.block X).box.Long (b^22-700*b) := by
  intro i
  have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  apply le_trans _ (log_le_log (by positivity) (P.side X i).1)
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp]
  linarith only [hl i]

lemma close (hx : X ∈ I.sites) (hy : Y ∈ I.sites) (he : P.label X = P.label Y) (i : Fin I.n) :
    |((X i-Y i:ℤ):ℝ)| ≤ exp (-(500*b))*I.H i := by
  have h₁ := P.self hx
  have h₂ : Y ∈ (P.block X).support := by rw [P.support]; exact mem_filter.mpr ⟨hy,he.symm⟩
  obtain ⟨u,hu,he₁⟩ := mem_image.mp (((P.block X).mem_support _).mp h₁ i)
  obtain ⟨v,hv,he₂⟩ := mem_image.mp (((P.block X).mem_support _).mp h₂ i)
  have ha := mem_Ico.mp hu
  have ht := mem_Ico.mp hv
  rw [show (P.block X).step = 1 from rfl,Nat.cast_one,one_mul] at he₁ he₂
  apply le_trans _ (P.side X i).2
  exact_mod_cast (show |X i-Y i| ≤ ((P.block X).len i:ℤ) by rw [abs_le]; omega)

end Partition

end DF.Mesh
end FourTerm
